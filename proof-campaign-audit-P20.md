# P20 whole-node source and proof audit

Verdict: PASS. Independent reviewer: `/root/monotonicity_writer`. Exact integrated provider: `ExtensionPrinciple/Proofs/CylinderDecay.lean`, SHA-256 `b17501498fa2923220e219290997595daac2971f64d10fcdc61a42fd6f28ea52`.

Sole source: latest bounded-blueshift-extension.tex, lines 1716–1718 and 1795–1819. Graph dependencies: S, P03, P05, P07, P08, P17, P19. BV (4.10a) and (5.2) pass explicitly through P19; neither is proved. BV Theorems 5.1 and 3.1 are absent.

## Expanded binder inventory

- `ui, ell, Lambda, kappa, K, F`: concrete real parameters and the source fields.
- `hData`: SOURCE, exact OriginalData including the original punctured domain, regularity, signs, primitive differential laws, gauge and initial datum.
- `hBV410, hBV52`: explicit IMPORTED BV law hypotheses.
- `hGeometry`: PREDECESSOR P03 pointwise geometry.
- `hScalar`: PREDECESSOR P05 scalar conclusion.
- `hInterpolation`: PREDECESSOR P06 weighted derivative/interpolation conclusion.
- `hK` and universal `hCylinderGeometry`: PREDECESSOR P03 geometric witnesses; to be instantiated internally from the fixed root geometry witness.
- Returned H and eta: conclusions chosen before epsilon, cylinder and labels.
- Epsilon positivity and epsilon below eta: internal conditional small-threshold branch, supplied by P21 failure selection.
- Returned N: conclusion chosen after epsilon and before the cylinder and partition.
- Cylinder, its certification and exterior smallness: concrete conditional selector outputs, discharged by P21; no new root hypotheses.
- Actual times and FitsDurationBudget: concrete conditional producer output including certified labels, waiting time and exact full-interval durations.
- x in the actual suffix interval: universal conclusion locus, includes the cylinder's last certified endpoint.
- EXCESS: none. No estimated energy or variation is taken as a premise.

## Consumption and boundary check

P20a proves the uniform initial energy bound from P03 and P05. P20d produces the finite-step recurrence and short-segment square-root bound using a single H and variation constant from P17/P19; the actual extended variation values are internally identified, after finiteness. P20f proves the supplied budget's clock levels. P20c produces an actual finite floor partition to each queried endpoint with a remainder strictly shorter than one full interval. Its floor inequalities and the clock levels prove the floor count is at least N. P20b iterates only those certified full steps and chooses the geometric cutoff after epsilon. P20e bounds the forcing tail and short-interval quadratic error. Thus the last full endpoint has energy at most epsilon times radius / 32 and the queried endpoint has energy at most epsilon times radius / 8. P08 produces energy nonnegativity; energy monotonicity is not assumed. Zero steps, zero energies and a degenerate final remainder are covered.

The final-byte independent review found no defect, unaccounted dependency or excess binder. Root inspection verified actual focused/direct/full pp.all theorem-body and axiom outputs, all exit 0 with stable before/after hashes. Only propext, Classical.choice and Quot.sound occur. Frozen sources, declarations, modules, manifests and all accepted provider bytes remain unchanged. No root closure is claimed by this internal node.
