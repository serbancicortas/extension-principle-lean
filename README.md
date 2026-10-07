# ExtensionPrinciple

Lean formalization of the latest paper “Uniformly bounded blueshift and
continuation at the centre”. The approved proof campaign is complete: all eight
frozen keystone propositions and both frozen root propositions have compiled,
hash-sealed, independently audited proof providers. The four Christodoulou BV
black boxes remain explicit hypotheses; they are not internally proved or
introduced as global axioms. See [AGENTS.md](AGENTS.md) for project requirements.

The final root provider is `ExtensionPrinciple.Proofs.Main`; the decay provider
is `ExtensionPrinciple.Proofs.Decay`. Frozen statement modules and manifests
remain byte-for-byte unchanged, including their historical freeze-time
UNPROVED metadata. Current PROVED status is recorded in separate
`proof-campaign-seal-*.json` certificates, `proof-campaign-status.md`, and
`proof-campaign-completion.json`. `proof-campaign-provider-hashes.json` records
all 513 accepted provider modules. Final concise audit certificates are retained;
raw reviews, logs and temporary probes are excluded.

Verify the durable identities with `python3 scripts/check_campaign_integrity.py`.
Build the roots with `bash scripts/lake.sh build ExtensionPrinciple.Proofs.Main`.
The backup verification record lists the exact-type and axiom checks performed
for all ten frozen targets. Only `propext`, `Classical.choice`, and `Quot.sound`
are permitted in their axiom closures. No `sorry`, project axiom, or proof
placeholder is present.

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
The completed campaign additionally passed the two-CPU build of all accepted
provider modules and exact-type/axiom checks for all ten targets.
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
