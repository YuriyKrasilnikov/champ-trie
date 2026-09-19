//! Memory footprint of one map under a few workloads.
//!
//! Every workload is measured in named windows, `baseline` (before the map
//! exists) and `torn_down` (after it was dropped) always among them. Each
//! window reports the allocator's cumulative requests and its live bytes,
//! counted by a wrapper around the system allocator, the map's own
//! `memory_report`, and the process high-water mark from `/proc/self/status`
//! at that moment. The kernel updates this mark lazily, so the value read at
//! a window is the mark as reported at that moment — a lower bound on the
//! process's true peak, not an exact per-window reading of it — and can even
//! come back lower than an earlier window's reading.
//!
//! `peak_live_bytes` is a per-window maximum: reading it resets the running
//! maximum to the live bytes at that moment, so the *next* window's own
//! `peak_live_bytes` covers only what happens between the two readings,
//! never anything from an earlier window. `lifetime_peak_live_bytes` keeps
//! the un-reset running maximum since the process started, for comparison
//! against a reading taken this way.
//!
//! ```text
//! cargo run --release --example memprobe -- growth 1000000
//! cargo run --release --example memprobe -- every1000 1000000
//! cargo run --release --example memprobe -- overlap 1000000
//! cargo run --release --example memprobe -- overlap_max 1000000
//! cargo run --release --example memprobe -- every1000_held 1000000 32
//! cargo run --release --example memprobe -- anchor_rolling 1000000
//! ```
//!
//! A third, optional argument overrides
//! `MemoryPolicy::dead_tracking_bytes` in mebibytes for the modes that build
//! a map (`growth`, `every1000`, `every1000_held`, `anchor_rolling`,
//! `checkpoints`); omitted, those modes keep the library's own default.

use std::alloc::{GlobalAlloc, Layout, System};
use std::fs;
use std::sync::atomic::{AtomicU64, Ordering};

use champ_trie::{ChampCheckpoint, ChampMap, MemoryPolicy, MemoryReport};

struct Counting;

static REQUESTED: AtomicU64 = AtomicU64::new(0);
static LIVE: AtomicU64 = AtomicU64::new(0);
/// Running maximum of `LIVE` since the last time a window reading reset it.
static PEAK: AtomicU64 = AtomicU64::new(0);
/// Running maximum of `LIVE` since the process started; never reset.
static LIFETIME_PEAK: AtomicU64 = AtomicU64::new(0);

fn bytes(size: usize) -> u64 {
    u64::try_from(size).expect("allocation size fits u64")
}

fn add_live(size: u64) {
    let live = LIVE.fetch_add(size, Ordering::Relaxed) + size;
    PEAK.fetch_max(live, Ordering::Relaxed);
    LIFETIME_PEAK.fetch_max(live, Ordering::Relaxed);
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

// SAFETY: every method forwards to the system allocator with the caller's
// layout and pointer unchanged; the counters are plain atomics.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded unchanged.
        let pointer = unsafe { System.alloc(layout) };
        if !pointer.is_null() {
            REQUESTED.fetch_add(bytes(layout.size()), Ordering::Relaxed);
            add_live(bytes(layout.size()));
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        // SAFETY: forwarded unchanged.
        unsafe { System.dealloc(pointer, layout) };
        LIVE.fetch_sub(bytes(layout.size()), Ordering::Relaxed);
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: forwarded unchanged.
        let replacement = unsafe { System.realloc(pointer, layout, new_size) };
        if !replacement.is_null() {
            let old = bytes(layout.size());
            let new = bytes(new_size);
            REQUESTED.fetch_add(new, Ordering::Relaxed);
            if new >= old {
                add_live(new - old);
            } else {
                LIVE.fetch_sub(old - new, Ordering::Relaxed);
            }
        }
        replacement
    }
}

#[derive(Clone, Copy)]
struct Window {
    requested: u64,
    live: u64,
    peak_live: u64,
    lifetime_peak_live: u64,
    vm_hwm_kib: u64,
    report: Option<MemoryReport>,
}

/// Reads the current window and starts the next one: `peak_live` is this
/// window's own maximum, and reading it resets the running maximum to the
/// live bytes read here, so a later call's `peak_live` cannot include
/// anything from before this point.
fn window(report: Option<&MemoryReport>) -> Window {
    let live = LIVE.load(Ordering::Relaxed);
    let w = Window {
        requested: REQUESTED.load(Ordering::Relaxed),
        live,
        peak_live: PEAK.load(Ordering::Relaxed),
        lifetime_peak_live: LIFETIME_PEAK.load(Ordering::Relaxed),
        vm_hwm_kib: vm_hwm_kib(),
        report: report.copied(),
    };
    PEAK.store(live, Ordering::Relaxed);
    w
}

fn report_json(r: &MemoryReport) -> String {
    format!(
        "{{\"allocated\":[{},{},{}],\"live\":[{},{},{}],\"reusable\":[{},{},{}],\
         \"capacity\":[{},{},{}],\
         \"slot_bytes\":[{},{},{}],\"allocated_bytes\":{},\"live_bytes\":{},\
         \"capacity_bytes\":{},\"checkpoints_held\":{},\"checkpoint_records\":{},\
         \"checkpoint_record_bytes\":{},\"scratch_bytes\":{},\
         \"dead_tracking_bytes\":[{},{},{}]}}",
        r.allocated.nodes,
        r.allocated.entries,
        r.allocated.children,
        r.live.nodes,
        r.live.entries,
        r.live.children,
        r.reusable.nodes,
        r.reusable.entries,
        r.reusable.children,
        r.capacity.nodes,
        r.capacity.entries,
        r.capacity.children,
        r.slot_bytes.nodes,
        r.slot_bytes.entries,
        r.slot_bytes.children,
        r.allocated_bytes(),
        r.live_bytes(),
        r.capacity_bytes(),
        r.checkpoints.held,
        r.checkpoints.records,
        r.checkpoints.record_bytes,
        r.scratch.scratch_bytes(),
        r.dead_tracking_bytes.nodes,
        r.dead_tracking_bytes.entries,
        r.dead_tracking_bytes.children,
    )
}

fn window_json(name: &str, w: &Window) -> String {
    let report = w
        .report
        .as_ref()
        .map_or_else(|| "null".to_string(), report_json);
    format!(
        "\"{name}\":{{\"requested_bytes\":{},\"live_bytes\":{},\"peak_live_bytes\":{},\
         \"lifetime_peak_live_bytes\":{},\"vm_hwm_kib\":{},\"map\":{report}}}",
        w.requested, w.live, w.peak_live, w.lifetime_peak_live, w.vm_hwm_kib
    )
}

fn vm_hwm_kib() -> u64 {
    fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|status| {
            status
                .lines()
                .find(|line| line.starts_with("VmHWM:"))
                .and_then(|line| line.split_whitespace().nth(1))
                .and_then(|value| value.parse().ok())
        })
        .unwrap_or(0)
}

fn keys(count: u64) -> impl Iterator<Item = u64> {
    0..count
}

/// Named windows a workload reports, in recording order.
type Windows = Vec<(&'static str, Window)>;

/// Builds by single inserts, then overwrites every key.
fn growth(count: u64, policy: MemoryPolicy) -> Windows {
    let mut map: ChampMap<u64, u64> = ChampMap::with_policy(policy);
    for key in keys(count) {
        map.insert(key, key);
    }
    let built = window(Some(&map.memory_report()));
    for key in keys(count) {
        map.insert(key, key + 1);
    }
    let worked = window(Some(&map.memory_report()));
    drop(map);
    vec![
        ("built", built),
        ("worked", worked),
        ("torn_down", window(None)),
    ]
}

/// Builds in bulk. There is no separate worked phase, so the built window
/// is reported twice.
fn bulk(count: u64) -> Windows {
    let map: ChampMap<u64, u64> = ChampMap::build_from_iter(keys(count).map(|k| (k, k)));
    let built = window(Some(&map.memory_report()));
    drop(map);
    vec![
        ("built", built),
        ("worked", built),
        ("torn_down", window(None)),
    ]
}

/// Builds by single inserts with a checkpoint every 1000 inserts; `held`
/// keeps every checkpoint alive, otherwise only the latest one.
fn every_1000(count: u64, held: bool, policy: MemoryPolicy) -> Windows {
    let mut map: ChampMap<u64, u64> = ChampMap::with_policy(policy);
    let mut checkpoints: Vec<ChampCheckpoint<u64, u64>> = Vec::new();
    for key in keys(count) {
        if key % 1000 == 0 {
            if !held {
                checkpoints.clear();
            }
            checkpoints.push(map.checkpoint());
        }
        map.insert(key, key);
    }
    let built = window(Some(&map.memory_report()));
    drop(checkpoints);
    let worked = window(Some(&map.memory_report()));
    drop(map);
    vec![
        ("built", built),
        ("worked", worked),
        ("torn_down", window(None)),
    ]
}

/// Holds `count` checkpoints of a million-entry map, then `count` clones of
/// one checkpoint.
fn checkpoints(count: u64, policy: MemoryPolicy) -> Windows {
    let mut map: ChampMap<u64, u64> = ChampMap::build_from_iter(keys(1_000_000).map(|k| (k, k)));
    map.set_memory_policy(policy);
    let handles: Vec<ChampCheckpoint<u64, u64>> = keys(count).map(|_| map.checkpoint()).collect();
    let held = window(Some(&map.memory_report()));
    drop(handles);
    let one = map.checkpoint();
    let clones: Vec<ChampCheckpoint<u64, u64>> = keys(count).map(|_| one.clone()).collect();
    let with_clones = window(Some(&map.memory_report()));
    drop(clones);
    drop(one);
    drop(map);
    vec![
        ("held", held),
        ("with_clones", with_clones),
        ("torn_down", window(None)),
    ]
}

/// Builds a tenth of `count` keys, then holds a checkpoint over the rest
/// of the run and additionally rolls a second one every 1000 inserts,
/// releasing the previous rolling checkpoint each time it takes a new
/// one: the held checkpoint's own saved length reaches the first tenth,
/// so this shows both what holding it genuinely costs — every one of
/// those keys' own nodes, entry and child blocks that a later insert
/// copies away stays allocated for the rest of the run — and that nothing
/// past that length is held down with it.
fn anchor_rolling(count: u64, policy: MemoryPolicy) -> Windows {
    let boundary = count / 10;
    let mut map: ChampMap<u64, u64> = ChampMap::with_policy(policy);
    for key in keys(boundary) {
        map.insert(key, key);
    }
    let anchor = map.checkpoint();
    let mut rolling: Option<ChampCheckpoint<u64, u64>> = None;
    for key in boundary..count {
        if key % 1000 == 0 {
            rolling = Some(map.checkpoint());
        }
        map.insert(key, key);
    }
    let built = window(Some(&map.memory_report()));
    drop(rolling);
    let worked = window(Some(&map.memory_report()));
    drop(anchor);
    drop(map);
    vec![
        ("built", built),
        ("worked", worked),
        ("torn_down", window(None)),
    ]
}

/// Builds `count` keys in bulk, overwrites every one of them in a single
/// batch, inserts one fresh key, then drops the map. `policy` governs
/// scratch retention throughout.
fn overlap(count: u64, policy: MemoryPolicy) -> Windows {
    let mut map: ChampMap<u64, u64> = ChampMap::build_from_iter(keys(count).map(|k| (k, k)));
    map.set_memory_policy(policy);
    let built = window(Some(&map.memory_report()));
    map.batch_extend(keys(count).map(|k| (k, k + 1)));
    let overwritten = window(Some(&map.memory_report()));
    map.insert(count, 0);
    let settled = window(Some(&map.memory_report()));
    drop(map);
    vec![
        ("built", built),
        ("overwritten", overwritten),
        ("settled", settled),
        ("torn_down", window(None)),
    ]
}

fn main() {
    let mut args = std::env::args().skip(1);
    let mode = args.next().unwrap_or_else(|| "growth".to_string());
    let count: u64 = args
        .next()
        .map_or(1_000_000, |value| value.parse().expect("count is a number"));
    let dead_tracking_mib: Option<u64> = args
        .next()
        .map(|value| value.parse().expect("dead-tracking mebibytes is a number"));
    let policy = dead_tracking_mib.map_or_else(MemoryPolicy::default, |mib| {
        MemoryPolicy::new().with_dead_tracking_bytes(
            usize::try_from(mib * 1024 * 1024).expect("dead-tracking bytes fit usize"),
        )
    });
    let baseline = window(None);
    let windows = match mode.as_str() {
        "growth" => growth(count, policy),
        "bulk" => bulk(count),
        "every1000" => every_1000(count, false, policy),
        "every1000_held" => every_1000(count, true, policy),
        "anchor_rolling" => anchor_rolling(count, policy),
        "checkpoints" => checkpoints(count, policy),
        "overlap" => overlap(count, MemoryPolicy::default()),
        "overlap_max" => overlap(
            count,
            MemoryPolicy::new().with_retained_scratch_bytes(usize::MAX),
        ),
        other => panic!(
            "unknown mode {other}: growth, bulk, every1000, every1000_held, \
             anchor_rolling, checkpoints, overlap, overlap_max"
        ),
    };
    let mut sections = window_json("baseline", &baseline);
    for (name, window) in &windows {
        sections.push(',');
        sections.push_str(&window_json(name, window));
    }
    println!(
        "{{\"format\":5,\"mode\":\"{mode}\",\"count\":{count},\"units\":\"bytes; slots; KiB\",{sections}}}",
    );
}
