# Project requirements

## Source and authorization

The sole mathematical source is the latest paper “Uniformly bounded blueshift
and continuation at the centre”, to be supplied as
`bounded-blueshift-extension.tex` and `bounded-blueshift-extension.pdf`.
Exclude earlier drafts, audit documents, and auxiliary research bundles.
Both source files have been supplied and their SHA-256 hashes verified:

- TeX: `d72ca1ad418e9cde39301519fcbbff0bc7cd14fad216275f295734231726ef37`
- PDF: `a4851446e976379a3fbbe12695836872225263b83120e571c23e349feb1081da`

Preserve both files unchanged. Mathematical work remains paused until the
user approves the next stage. Backup preparation does not authorize it.

## Theorem boundary

Results imported from Christodoulou’s BV paper must be explicit hypotheses
of the Lean theorem. Do not prove those imported results or introduce them
as global axioms. Show the precise hypothesis list and the complete proposed
Lean theorem declaration to the user before freezing it. Internal proof
steps must still be proved; do not turn missing internal arguments into
additional hypotheses.

## Agents and resources

Future formalization has a maximum of six concurrent AI agents total,
including the orchestrator and reviewers. Start with fewer. The setup stage
uses only one agent and stops after setup and verification.

Preserve the installed Lean version, pinned dependencies, scratch storage
arrangement, and existing work. Lean is pinned to `leanprover/lean4:v4.35.0-rc3`.
Keep `lake-manifest.json` and the exact mathlib revision in `lakefile.toml`.
Do not upgrade dependencies or the toolchain without user authorization.

Use `ELAN_HOME=/scratch/sc8152/elan` and
`MATHLIB_CACHE_DIR=/scratch/sc8152/mathlib-cache`.
Preserve `.lake` as a link to `/scratch/sc8152/extension-principle-lean/lake`.
Keep large downloads, dependencies, build outputs, and temporary checkouts
under `/scratch/sc8152`; home quota is 8 GB.
Use mathlib’s prebuilt cache and modest parallelism on crunchy1.
Use `bash scripts/lake.sh build` for builds and
`bash scripts/lake.sh env lean -j2 ExtensionPrinciple.lean` for the smoke test.
The wrapper sets `LEAN_NUM_THREADS=2`, restricts subprocesses to two CPUs,
and configures the cache downloader to use the server's CA bundle with
verified TLS. Use it for cache retrieval (`exe cache get`) as well.

Armstrong’s complete skill folders are linked from the persistent checkout
`/scratch/sc8152/LeanAutoformalizationSkills` using its project-only installer.
Preserve supporting resources and existing skills. Report conflicts before
any replacement. Machine-specific skill links must remain excluded from Git.
