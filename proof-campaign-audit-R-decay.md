# Exact frozen decay-root audit

PASS, independent reviewer `/root/packet_reviewer`, bound to `ExtensionPrinciple/Proofs/Decay.lean` SHA-256 `7d794bbfe8c137a2fa6172cff32420dbce17a4d13f0b74b47a80574806ca94c0`. Target: `ExtensionPrinciple.uniformly_bounded_blueshift_implies_mu_decay`, manifest declaration hash `a4433a918fdab7e5a19b4416ec2389447e9ac74b46e9b2481a8d3cd4094b7150`. Source: latest TeX119–128 and1886–1922, with standing data and imported field equations from the same latest paper.

## Expanded binder classification

| Binders | Meaning | Classification |
| --- | --- | --- |
| ui, F | Initial label and concrete source fields | TYPING (2) |
| hui | ui<0 | STANDING |
| hRegularity | C1 source lambda, nu, phi, theta, zeta | STANDING |
| hCentre | Continuous r,m,mu, regular axis values, positive off-axis radius | STANDING |
| hGauge | Initial radius and lambda gauge | STANDING |
| hSigns | Positive lambda, negative nu, 0<=mu<1 on original points | STANDING |
| hDatum | C1 neighborhood initial alpha datum and trace agreement | STANDING |
| hRu, hRv | Both radius differential laws | STANDING (explicit imported laws) |
| hPhiU, hPhiV | Both scalar differential laws | STANDING (explicit imported laws) |
| hLambdaU, hNuV | Both focusing differential laws | STANDING (explicit imported laws) |
| hMassU, hMassV | Both mass differential laws | STANDING (explicit imported laws) |
| hThetaU, hZetaV | Both wave transport laws | STANDING (explicit imported laws) |
| hBV410, hBV52 | BV (4.10a) and (5.2) | SOURCE (explicit imported black-box laws) |
| hBlueshift | A finite nonnegative uniform bound for the actual extended-real blueshift integral | SOURCE |

SOURCE3, STANDING16, TYPING2, RULED0, EXCESS0. The 19 mathematical hypotheses match the exact frozen target. All ten primitive imported differential laws and the two specially identified BV equations remain explicit inputs; none is proved or declared globally.

## Source and producer consumption

The exact provider builds OriginalData from the frozen binders and obtains the finite blueshift witness from the actual hypothesis. P03 produces uniform geometry; K=Lambda/ell>=1 is derived at a certified axis point. P05, P06 and P18 produce scalar, interpolation and terminal-cone bounds. P20 chooses H and eta before the failure selector chooses epsilon. P21 produces the late failure, envelope and crossing data; its accepted long-cylinder producer is instantiated with the already fixed geometry constants. One actual cylinder supplies its exterior estimate, duration budget and retained high-mass witness. The same cylinder and times are passed to P20. P08 gives m<=Q, contradicting epsilon*radius/4<m<=Q<=epsilon*radius/8. The negated decay conclusion is only an internal contradiction assumption.

The conclusion is exactly MuDecay: for every positive epsilon, a late initial cutoff exists and every actual original-domain point beyond it satisfies mu F u v<epsilon. The missing endpoint (0,0) is outside the original domain; its regular limiting face remains included. No continuation, uniqueness, decay estimate or internal energy/variation bound is added as a premise. BV Theorems5.1 and3.1 are absent from this branch.

Focused build, direct elaboration and the scratch-only explicitly annotated pp.all frozen-target/proof-body/axiom probe all actually exited0 at unchanged provider bytes. Root inspected the commands, exits, before/after hashes and probe inputs. Axiom closure: propext, Classical.choice, Quot.sound only. Frozen sources, 13 modules, all recorded declaration hashes and manifests remain unchanged. Independent final-byte whole-root audit PASS with no required correction or unresolved mathematical question.
