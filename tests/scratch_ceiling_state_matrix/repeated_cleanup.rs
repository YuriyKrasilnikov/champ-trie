use super::*;

#[derive(Default)]
struct DebtRecord {
    drops: std::sync::atomic::AtomicUsize,
    drops_during_unwind: std::sync::atomic::AtomicUsize,
    armed: AtomicBool,
}

#[derive(Default)]
struct PayloadRecord {
    drops: std::sync::atomic::AtomicUsize,
    drops_during_unwind: std::sync::atomic::AtomicUsize,
}

struct Payload {
    position: usize,
    record: Arc<PayloadRecord>,
}

impl Drop for Payload {
    fn drop(&mut self) {
        self.record.drops.fetch_add(1, Ordering::SeqCst);
        if std::thread::panicking() {
            self.record
                .drops_during_unwind
                .fetch_add(1, Ordering::SeqCst);
        }
    }
}

struct DebtValue {
    record: Arc<DebtRecord>,
    position: usize,
    payload: Arc<PayloadRecord>,
}

impl Clone for DebtValue {
    fn clone(&self) -> Self {
        Self {
            record: Arc::clone(&self.record),
            position: self.position,
            payload: Arc::clone(&self.payload),
        }
    }
}

impl Hash for DebtValue {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

impl Drop for DebtValue {
    fn drop(&mut self) {
        self.record.drops.fetch_add(1, Ordering::SeqCst);
        if std::thread::panicking() {
            self.record
                .drops_during_unwind
                .fetch_add(1, Ordering::SeqCst);
            return;
        }
        if self.record.armed.swap(false, Ordering::SeqCst) {
            std::panic::panic_any(Payload {
                position: self.position,
                record: Arc::clone(&self.payload),
            });
        }
    }
}

/// Cleanup debt has no promised destructor order. Each caught payload has an
/// individual identity and destructor record, while every old value stays
/// armed until its individual draining call reaches it.
macro_rules! assert_repeated_cleanup_panics {
    ($name:literal, $map:expr) => {{
        const COUNT: usize = 4;
        let records: Vec<_> = (0..COUNT)
            .map(|_| Arc::new(DebtRecord::default()))
            .collect();
        let payloads: Vec<_> = (0..COUNT)
            .map(|_| Arc::new(PayloadRecord::default()))
            .collect();
        let replacements: Vec<_> = (0..COUNT)
            .map(|_| Arc::new(DebtRecord::default()))
            .collect();
        let mut map = $map;
        map.batch_extend((0..COUNT).map(|key| {
            (
                key,
                DebtValue {
                    record: Arc::clone(&records[key]),
                    position: key,
                    payload: Arc::clone(&payloads[key]),
                },
            )
        }));
        for record in &records {
            record.armed.store(true, Ordering::SeqCst);
        }
        let mut caught = Vec::new();
        let mut overwrite = Some((0..COUNT).map(|key| {
            (
                key,
                DebtValue {
                    record: Arc::clone(&replacements[key]),
                    position: COUNT,
                    payload: Arc::new(PayloadRecord::default()),
                },
            )
        }));
        loop {
            let result = catch_unwind(AssertUnwindSafe(|| {
                if let Some(entries) = overwrite.take() {
                    map.batch_extend(entries);
                } else {
                    map.batch_extend(std::iter::empty());
                }
            }));
            let Err(payload) = result else { break };
            let payload = payload
                .downcast::<Payload>()
                .expect("cleanup payload identity");
            let position = payload.position;
            assert!(position < COUNT, "{} must resume a cleanup payload", $name);
            assert!(
                !caught.contains(&position),
                "{} cannot panic one value twice",
                $name
            );
            assert_eq!(
                payloads[position].drops.load(Ordering::SeqCst),
                0,
                "{} payload stays owned while caught",
                $name
            );
            drop(payload);
            assert_eq!(
                payloads[position].drops.load(Ordering::SeqCst),
                1,
                "{} payload drops after unwinding",
                $name
            );
            assert_eq!(
                payloads[position]
                    .drops_during_unwind
                    .load(Ordering::SeqCst),
                0,
                "{} payload cannot drop while unwinding",
                $name
            );
            caught.push(position);
            let scratch = map.memory_report().scratch;
            assert_eq!(
                scratch.plan_scratch_bytes(),
                scratch.entry_buffer.bytes(),
                "only debt remains retained"
            );
        }
        assert_eq!(caught.len(), COUNT, "{} drains every old value", $name);
        assert_eq!(
            plan_scratch_bytes(&map),
            0,
            "{} final drain settles scratch",
            $name
        );
        assert!(
            records
                .iter()
                .all(|record| record.drops.load(Ordering::SeqCst) == 1)
        );
        assert!(
            records
                .iter()
                .all(|record| record.drops_during_unwind.load(Ordering::SeqCst) == 0)
        );
        drop(map);
        assert!(
            replacements
                .iter()
                .all(|record| record.drops.load(Ordering::SeqCst) == 1)
        );
        assert!(
            replacements
                .iter()
                .all(|record| record.drops_during_unwind.load(Ordering::SeqCst) == 0)
        );
    }};
}

#[test]
fn repeated_cleanup_panics_keep_each_remaining_value_and_payload_intact() {
    assert_repeated_cleanup_panics!("ChampMap", ChampMap::with_policy(zero_policy()));
    assert_repeated_cleanup_panics!("ChampMapSync", ChampMapSync::with_policy(zero_policy()));
}
