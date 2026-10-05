# ExtensionPrinciple

Lean library for a future formalization of the latest paper
“Uniformly bounded blueshift and continuation at the centre”.
Mathematical work is paused pending explicit user approval; the current module
only imports Mathlib as a setup smoke test. See [AGENTS.md](AGENTS.md) for the
source restrictions and theorem approval requirements.

## Reproducible dependency setup

Lean is pinned to **4.35.0-rc3** in `lean-toolchain`. Mathlib is pinned to
**v4.35.0-rc3**, commit `c55e6e786f49471c72fbddbec5415808896aec1e`.
`lake-manifest.json` records the exact transitive dependency revisions.
Preserve these pins.

On crunchy1, `.lake` links to
`/scratch/sc8152/extension-principle-lean/lake`. The installed toolchain,
dependencies, cache, build outputs, and skill checkout remain on scratch.
The link and machine-specific skill links are excluded from Git.

Run from the project directory:

```bash
bash scripts/lake.sh exe cache get
bash scripts/lake.sh env lean -j2 ExtensionPrinciple.lean
bash scripts/lake.sh build
```

The wrapper is configured for crunchy1 and limits subprocesses to two CPUs.
It preserves verified TLS for mathlib's static curl using the server CA bundle.
Setup verification passed for the direct Lean smoke test and Lake library build.
Other machines need their own storage paths and certificate configuration.

## Source integrity

The only mathematical source files are:

| File | SHA-256 |
| --- | --- |
| `bounded-blueshift-extension.tex` | `d72ca1ad418e9cde39301519fcbbff0bc7cd14fad216275f295734231726ef37` |
| `bounded-blueshift-extension.pdf` | `a4851446e976379a3fbbe12695836872225263b83120e571c23e349feb1081da` |

Preserve both files unchanged. Earlier drafts, audits, and auxiliary research
bundles are excluded from this backup.

## Local skills

All 12 Armstrong skills are installed project-only as complete-folder links
to `/scratch/sc8152/LeanAutoformalizationSkills`, checkout commit
`601fe274276d93052ef645f0ff2c1a355e8e5b16`.
The installer dry run found no conflicts, and the resource verifier passed.
The checkout must remain in place; its local links are not committed.
Collection: https://github.com/scottnarmstrong/LeanAutoformalizationSkills
