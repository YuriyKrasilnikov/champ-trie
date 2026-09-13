# champ-trie release comparison

This standalone benchmark package runs the candidate source alongside the two
published releases champ-trie 0.2.0 and champ-trie 0.3.0 in the same
Criterion process, on identical input data and the same host. It is separate
from the library package because cross-version comparison is a release-level
experiment, not a dependency of `champ-trie`.

Every workload drives all three map implementations through one shared
`Participant` trait, so the timed code never branches on which release it
holds. champ-trie 0.2.0 constructs and extends through the standard
`FromIterator`/`Extend` traits, its own pre-existing API; champ-trie 0.3.0 and
the candidate construct and extend through their `build_from_iter` and
`batch_extend` methods. `checkpoint` and `rollback` are already a shared
method name across all three and need no such split.

The comparison covers only operations with the same public meaning across all
three. Candidate-only operations (`extend_rebuild_whole_map`, for example)
remain in the root benchmark suite, where their explicit alternatives are
measured directly.

The workload matrix keeps two mutation projections distinct. The
`build_and_extend_disjoint` group is end-to-end and times construction plus
extension. The `extend_disjoint_update_only` and
`extend_full_overlap_update_only` groups build a fresh base outside every
timed region and measure only `extend`. A fresh base is required: recycling a
map through rollback would retain allocator capacity and silently turn later
observations into a different, warmed allocation regime.

Full-hash collision timing stops at 255 entries because that is the largest
bucket champ-trie 0.2.0 can represent. Its panic at 256 entries, next to
champ-trie 0.3.0's and the candidate's shared expanded `u32` domain, is a
semantic quality delta and is checked separately rather than being disguised
as a missing timing sample.

Run it from the repository root with:

```console
cargo bench --locked --manifest-path benchmarks/release-comparison/Cargo.toml
```

Each workload benchmarks three functions — `v0.2.0`, `v0.3.0`, and
`candidate` — inside one Criterion group, so a single run produces every
sample the delta tables below need.

`workloads.tsv` is the closed expected matrix for the public report.
`render_criterion_delta.py` renders one delta table per baseline (candidate
against v0.2.0, and candidate against v0.3.0) from that one Criterion run; it
rejects missing, extra, and duplicate observations, including a workload for
which either baseline disappeared. Criterion's per-function confidence
intervals remain marginal estimates; the report does not construct or claim a
paired ratio confidence interval.

The `raw_pairs` binary executes the same closed logical workload matrix and
emits two paired series per repetition — candidate against v0.2.0, and
candidate against v0.3.0 — each alternating AB/BA order independently. Every
row carries a `baseline` column naming which of the two series it belongs to,
alongside the exact pair ID, execution position, version, elapsed
nanoseconds, and a deterministic content witness. Its update-only timer has
the same fresh-base boundary as the Criterion harness:

```console
cargo run --release --locked \
  --manifest-path benchmarks/release-comparison/Cargo.toml \
  --bin raw_pairs -- --repetitions 15 > target/raw-pairs.tsv
```

The runner aborts on a cross-version witness mismatch. Witness construction is
outside measured intervals; lookup fixtures are validated first, then time the
same wrapping checksum used by Criterion. It records evidence but does not
calculate a winner; draw performance conclusions only from controlled repeated
runs and a paired analysis appropriate to the question.

`validate_raw_pairs.py` accepts `--baseline` once per baseline present in the
file (`--baseline v0.2.0 --baseline v0.3.0` for the full matrix); every listed
baseline's series must be complete for the file to validate.
