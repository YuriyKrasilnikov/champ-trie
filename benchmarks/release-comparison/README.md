# champ-trie release comparison

This standalone benchmark package runs the last published v0.2 API and the
current v0.3 source in the same Criterion process, on identical input data and
the same host. It is separate from the library package because cross-version
comparison is a release-level experiment, not a dependency of `champ-trie`.

The comparison covers only operations with the same public meaning in both
releases. New v0.3-only operations (`build_from_iter`, `batch_extend`, and
`extend_rebuild_whole_map`) remain in the root benchmark suite, where their
explicit alternatives are measured directly.

The workload matrix keeps two mutation projections distinct. The
`build_and_extend_disjoint` group is end-to-end and times construction plus
extension. The `extend_disjoint_update_only` and
`extend_full_overlap_update_only` groups build a fresh base outside every
timed region and measure only `extend`. A fresh base is required: recycling a
map through rollback would retain allocator capacity and silently turn later
observations into a different, warmed allocation regime.

Full-hash collision timing stops at 255 entries because that is the largest
bucket v0.2 can represent. The v0.2 panic at 256 and v0.3's expanded `u32`
domain are a semantic quality delta and are checked separately rather than
being disguised as a missing timing sample.

Run it from the repository root with:

```console
cargo bench --locked --manifest-path benchmarks/release-comparison/Cargo.toml
```

`workloads.tsv` is the closed expected matrix for the public report. The
renderer rejects missing, extra, and duplicate observations, including a
workload for which both versions disappeared. Criterion's per-function
confidence intervals remain marginal estimates; the report does not construct
or claim a paired ratio confidence interval.

The `raw_pairs` binary executes the same closed logical workload matrix in
alternating AB/BA order and emits exact pair IDs, execution positions, versions,
elapsed nanoseconds, and deterministic content witnesses. Its update-only
timer has the same fresh-base boundary as the Criterion harness:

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
