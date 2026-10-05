# Proposed extension-principle proof dependency graph

Status: PROPOSED; independently reviewed baseline, with orchestrator-reconciled planning corrections. Writer: `/root`; independent reviewers: `/root/review_a` and `/root/review_b`. No proof work, new Lean declaration, statement change, agent launch, commit, or push is authorized by this document. Every internal node has LEAN_STATUS: NOT_STARTED, LEAN_REF: -, LEAN_NOTE: -. Input leaves have ASSUMED or EXTERNAL status only. No mathematical result is claimed proved.

## Identity, scope, and workflow

Frozen baseline commit: `f67998aa37248eb6f49540fa6f06ed05462142c7`.

- Sole mathematical source: `bounded-blueshift-extension.tex`, SHA-256 `d72ca1ad418e9cde39301519fcbbff0bc7cd14fad216275f295734231726ef37`.
- Frozen interface: `ExtensionPrinciple/StatementInterface.lean`, SHA-256 `3821030d7706d7274851e790cb81dbf32c9c1bd58d20b8a7485a3cac167276f4`.
- Manifest: `frozen-statement-manifest.json`, SHA-256 `f7bbe9ed4a39787acedfcdfeb6975019cf52fe1a9506397ef61d7fbb95700d9f`.
- R-decay: manifest ID `uniformly_bounded_blueshift_implies_mu_decay_v3`, export `ExtensionPrinciple.uniformly_bounded_blueshift_implies_mu_decay`; declaration SHA-256 `a4433a918fdab7e5a19b4416ec2389447e9ac74b46e9b2481a8d3cd4094b7150`.
- R-joint: manifest ID `uniformly_bounded_blueshift_and_continuation_v3`, export `ExtensionPrinciple.uniformly_bounded_blueshift_and_continuation`; declaration SHA-256 `2920af3af9bf293cd2a562274c8c9ff65eab37ac19324dd2eec5ebf32913cb06`.

Read and applied the installed `lean-orchestrator` and `build-proof-dependency-graph` SKILL.md files. The user-directed existing whole-module proposition-definition freeze remains authoritative. Do not replace it with theorem placeholders, split the frozen module, invent elaborated ABI hashes, or modify its manifest. This is a proposed planning document, not a published skill-schema database. The installed publication linter expects a different one-declaration anchor/ABI schema, which is not supplied by this stage. Two independent reviews of the proposal baseline are recorded below. No new Lean statement or manifest entry is approved by those reviews; the corrected proposal is not a published skill-schema database. The source line references below are relative to the pinned TeX, not to old reports.

Extraction specification: roots are exactly the two manifest targets; source scope is lines 58–1963, with earlier explanatory passages used only to identify formulas and provenance. Lines 1966–2083 discuss WCC applications and bibliography, not additional proof dependencies. A substantive node carries a nontrivial estimate, construction, compactness/limit step, or conditional-premise discharge. Routine algebra, elementary parameter inequalities, and one-line consequences stay inside their owning node. Each conditional source lemma may use its stated local conditions, but every consumer must establish those conditions internally. Graph edges never authorize additional root hypotheses.

## Standing inputs and conventions

S is a bookkeeping leaf for the existing root premises, not a new Lean hypothesis package: `ui < 0`; `LocalC1Fields`, `RegularCentre`, `InitialGauge`, `UntrappedSigns`, `C1InitialAlphaOnNeighborhood` on the original triangle; the ten explicit radius, scalar, focusing, mass, and wave laws; and `UniformCompleteBlueshift`. It is ASSUMED. The ten differential laws are imported reduced Einstein–scalar laws already present as explicit binders; their derived logarithmic/radial identities belong to P02. Regularity/gauge/sign conventions are at TeX 58–117; equations at 379–415; uniform integral bound at 119–147 and 415–420.

| Input leaf | Existing hypothesis type | Use and boundary |
|---|---|---|
| E410 | `ExtensionPrinciple.AlphaRatioULaw` | BV (4.10a), p.1164; TeX 391–396. Explicit transport input, used by scalar bounds and cylinder trace identities. Never a proof node. |
| E52 | `ExtensionPrinciple.WeightedAlphaDerivativeULaw` | BV (5.2), p.1173; TeX 721–739 and 1745–1789. Explicit differentiated transport input. Do not rederive the BV equation or its mixed derivative as a prerequisite. |
| E51 | `ExtensionPrinciple.BVContinuation51` | BV Theorem 5.1, p.1172; TeX 1924–1957. Closed extension `closedTriangle 0 w1`, with `vstar < w1`. Only the continuation branch consumes this input. |
| E31 | `ExtensionPrinciple.BVUniqueness31` | BV Theorem 3.1, p.1148; TeX 1957–1963. Admissible closed developments based at 0, same C¹ alpha datum, agreement on intersection. Only the continuation branch consumes this input. |

These four leaves are EXTERNAL, are explicit local parameters, and have no implementation task. There are no BV proof nodes and no global axioms. Gronwall, Hardy, change of variables, FTC, positivity of Volterra iteration, and compactness are analytical prerequisites to prove or obtain from Mathlib, not extra external theorem premises. Singh/Liu–Li, the instability paper, Cicortas, and CTZ are cited as provenance or comparison; the latest paper supplies the arguments actually needed here. In particular, terminal-cone decay is proved by the disjoint-annulus argument, not assumed from the instability paper. The unused wave-map multiplier and AC/BV extensions are excluded.

Notation: `Q` is `originalTriangle ui`, including `v = 0` for `u < 0`, excluding `(0,0)`. `T = theta/lambda`, `A = alpha/lambda`, `P = r alpha'` using the frozen within-domain radial derivative; `f = mu*(-nu)/((1-mu)*r)`. Real-radius notation is a local coordinate representation constructed in P07; it does not replace the global field representation or rescale original u. A regular cylinder `[a0,a1] × [0,b]` means that all its original-chart points lie in Q, including its regular axis, with `b > 0` and `b ≤ r(a1,0)`. Boundary time is `dτ_b = (-nu_b) du`. Geometric cylinder conditions are precisely TeX 859–891: `1-mu ≥ κ > 0`, lapse ratio at most K ≥ 1 along entering rays, and axis arrival within Kb whenever the available boundary duration is at least Kb. These are internally produced by P03/P07 when applying conditional observation lemmas.

For every global estimate there is one choice of constants for the whole original Q, allowed to depend on its fixed data and finite blueshift bound, never on an evaluation point or a selected cone. All observation constants depend only on κ,K; threshold constants also depend on epsilon. Scalar additive shifts c are universally quantified after these constants. Cylinder radius, initial mass ratio, epsilon in the final contradiction, and cylinder endpoints are not allowed hidden constant dependencies.

## Nodes and direct dependencies

Each P-node below is an internal proof obligation. “Freeze” proposes future author review and freezing of its complete Lean statement; it does not freeze prose or create a declaration now. Each record states its conclusion, purpose, local conditions, constant scope, and direct predecessors. The source locator is also the consumer site supporting the listed edges; dependencies are conjunctive. No alternative proof routes are required.

### P01 — calculus, integral, and regular-axis infrastructure

**Statement/purpose.** From the existing regularity and differential laws, obtain classical FTC on compact off-axis characteristic segments; continuity/derivative restriction and translation rules; joint first-derivative control of r,m where needed; diagonal `nu + lambda = 0`; and the local axis limits needed for boundary integration. On compact regular sets derive `T = O(r)`, `m = O(r³)`, and `P → 0` where consumed. Convert finite nonnegative lintegrals to the real integrals used by the estimates, with measurability, integrability, endpoint-null-set, and monotone-exhaustion justifications. Constants for axis estimates are local, not uniform near the missing endpoint. These are several implementation helpers under one planning node, not a giant new standing assumption.

**Deps:** S. **Source:** 58–117, 332–355, 397–415, 460–480. **Freeze:** no; infrastructure API. This node must not reprove E52. In particular, its axis derivative identification must come from regularity and interior limits, not from a derivative within a singleton slice.

### P02 — internally derived reduced identities and mass monotonicity

**Statement/purpose.** Prove `m_r = (1-mu)T²/2`, `m_u ≤ 0`, radial mass monotonicity, the log(1-mu) u identity, the two radial lapse identities, and the focusing-coefficient radial derivative displayed in 399–412, on r>0. Include the quotient derivative identity `r*T_r = P-T`. Supply local continuous derivatives of ψ = r(φ-c) and its mixed wave equation from the primitive system, not a separate C² datum assumption.

**Deps:** S, P01. **Source:** 332–355, 379–415, 897–909. **Freeze:** no. Small algebraic consequences stay here.

### P03 — uniform geometry and limiting-cone blueshift

**Statement.** There exist ℓ,Λ,κ>0, valid throughout Q, with `ℓ ≤ lambda ≤ Λ`, `κ ≤ 1-mu ≤ 1`, `-nu ≥ ℓ`, and `ℓ*(-u) ≤ r(u,0) ≤ Λ*(-u)`. Also `∫ f(u,0) du ≤ B` on the limiting cone, for the same finite uniform bound B furnished by S. Set K=Λ/ℓ. Every contained cylinder has the boundary-ray ratio bound K and the precise axis-arrival implication/time bound in the geometric lemma.

**Purpose:** supplies nondegeneracy, terminal-cone integrability, and observation geometry without new premises. **Deps:** S, P01, P02. **Source/use:** 422–505, especially Fatou/monotone convergence 463–475 and boundary construction 482–505. **Freeze:** yes, joint geometry statement so constants are shared.

### P04 — strip bootstrap and concentration exclusion

**Statement.** For every selected incoming ray including v*=0 and every compact running-maximum interval, the strip of width `η=δ*r0(u*)/F` stays in Q; wedge lapse comparison, the weighted ray energy bound, transverse r,nu,m,zeta comparisons, lambda comparison, and theta comparison hold with constants independent of F,u*,v*, and the size of -nu0. The width-continuity bootstrap improves `|theta| ≤ K0*F` strictly and closes. At a maximizer, mass integration then bounds F uniformly.

**Purpose:** owns the weighted Cauchy–Schwarz step and all bootstrap discharge. **Deps:** S, P01, P02, P03. **Source/use:** 519–700, especially 555–565, 580–659, 663–698. **Freeze:** no separate strip anchor; bounded work packet beneath P05. No strip estimate becomes a root hypothesis.

### P05 — uniform scalar bounds

**Statement.** There exists C, uniform on Q, with `|T| + |A| + |phi| ≤ C`. Obtain theta/T bounds from P04; integrate E410 with the finite blueshift bound to control A; use phi=A-T.

**Deps:** S, E410, P03, P04. **Source/use:** 508–710, particularly 700–709. **Freeze:** yes.

### P06 — weighted radial derivative and cubic interpolation

**Statement.** There exists C, uniform on Q, with `|P| ≤ C` and `|T|³ ≤ C*mu`. Initial P boundedness follows from the original C¹ alpha datum and fixed gauge. E52 and its integrating factor yield the P bound. The interval of radius length `r*|T|/(8C0)` and radial mass integration yield the cubic bound, including the zero/axis cases by their own arguments.

**Deps:** S, E52, P01, P02, P03, P05. **Source/use:** 711–786. **Freeze:** yes, joint conclusion preserves the source's shared constant. Interpolation is internal, not imported BV (5.7)–(5.8).

### P07 — radius boundaries and one auxiliary chart

**Statement.** On each contained compact cylinder construct the unique C¹ curve v_b(u), with `v_b'=-nu_b/lambda_b`, strictly increasing boundary time τ_b, and the chart (s,t) of 824–850. Construct any needed positive-derivative extension of t to earlier labels internally. Prove invariance of boundary measure, scalar ratios, and boundary variation, and transport the P03 geometric conditions to every smaller cylinder with exactly κ,K. Derive the normalized outer-boundary identities r_s=-1,r_t=1 and the entered-ray/axis-label statements.

**Deps:** S, P01, P03. **Source/use:** 437–505, 801–893, 1199–1211. **Freeze:** no. Existence, inverse differentiability, and chart extension are substantive helpers; no new coordinate regularity hypothesis is allowed.

### P08 — shifted and intrinsic boundary energy balances

**Statement.** For arbitrary scalar shift c and regular fixed radius b, define ψ=r(φ-c), shifted energy `Ec=ψ_b²/(2b)-b*log(1-mu_b)/2`, and intrinsic `Qb=b*(T_b²-log(1-mu_b))/2`. Prove `Ec ≥ m_b`, `Qb ≥ m_b`, `Qb ≥ b*T_b²/2`; the shifted boundary balance 925–929 in normalized time; and the intrinsic fixed-u identity 230–235 with dissipation `b²/(2*(-nu_b))*(d phi_b/du)²`. Their integrated versions hold on every compact boundary interval.

**Deps:** S, P01, P02, P07. **Source/use:** 218–314 and 897–935. **Freeze:** no; shared analytical API, potentially several ordinary lemmas. Log positivity and the lapse factor must be retained.

### P09 — collar transport and annular deficit

**Statement.** With M0>0, boundary fluxes Jin,Jout,M+=M0+Jin and `2M+ < b < L`, the ray reaches b within the displayed `(L-b)+2M+*log((L-2M+)/(b-2M+))` duration. Before arrival, annular deficit is at most `exp(H)*(Jin+(2/d(b)-1)*Jout)` and inner ray mass is at least `M0-D*-Jout`, with d,H exactly as in the collar lemma.

**Deps:** S, P01, P02, P07, P08. **Source/use:** 949–1028. **Freeze:** no. Weighted Cauchy–Schwarz and Gronwall are internal steps.

### P10 — positive sideways Volterra comparison

**Statement.** Prove the sideways integral identity 1114–1119 and positivity comparison on a compact region stopped at radius ρL>0. A nonnegative boundary forcing at least q/2 implies ψ≥q/2 there; factorial bounds justify the convergent Neumann iteration. Obtain the final-slice positive-part ψ_r bound and ensuing mass lower bound. All kernel integration points remain inside that region.

**Deps:** S, P01, P02, P07. **Source/use:** 1107–1149; reused at 1171–1182 and 1569–1585. **Freeze:** no. Do not define an arbitrary resolvent witness with promised properties; prove existence/uniqueness of the integral-equation solution before consuming it.

### P11 — threshold boundary observation with quantitative orders

**Statement.** For κ>0,K≥1 and epsilon>0 in the nonempty mass-ratio range `epsilon ≤ 2M0/L ≤ 1-κ`, there exist positive Cepsilon,e(epsilon), depending only on κ,K,epsilon, such that every regular cylinder of duration Cepsilon*L satisfies `E > e(epsilon)*L`, for every c. For all sufficiently small positive epsilon, choices simultaneously satisfy `Cepsilon ≤ C*(1+|log epsilon|)` and `e(epsilon) ≥ epsilon³/(C*(1+|log epsilon|)²)` for C depending only on κ,K.

**Deps:** S, P03, P07, P08, P09, P10. **Source/use:** 1030–1150. **Freeze:** yes; preserve quantitative orders because P15 consumes them. Small initial ψ uses the preliminary total flux contradiction; large ψ uses P10.

### P12 — small-boundary-integral preliminary control

**Statement.** Under the local contradiction assumption `E ≤ δ*M0`, derive `ψ(0,L)² < M0*L`, `m(s,r) ≤ M*=Aκ*M0` with `Aκ=2+κ⁻¹`, `Ec(s,L) ≥ M0-E`, entered-ray axis-label bounds, the boundary coefficient a(s), `∫|a'|² ≤ 3(1+K)E`, and the primitive estimate `|∫γ(s)^t ψ_r(σ,L)dσ| ≤ sqrt(K*r*E)`. Constants independent of M0/L,δ.

**Deps:** S, P02, P07, P08, P10. **Source/use:** 1165–1249. **Freeze:** no. E≤δ*M0 is a temporary contradiction condition, never an assumption on the source theorem.

### P13 — weak collar, weighted resolvent, and remainder

**Statement.** For b0=32M*, L≥2b0 and the entered region D of 1261–1263, prove the weak collar bounds. For q=0,1/2,-1/2, the Volterra operator is invariant on D and has weighted norm at most 1/3. Construct its unique resolvent on those spaces, with norm at most 2; construct W=1+KW, prove 1≤W≤2 and its radial/time derivative bounds. Prove the age moment bound, the exact ψ=aW+primitive+R decomposition, `|R| ≤ C*M*/sqrt(r)*sqrt(E)`, and both derivative estimates 1363–1373 directly from the integral identity, not by differentiating an inequality.

**Deps:** S, P01, P02, P07, P10, P12. **Source/use:** 1241–1374. **Freeze:** no separate anchor yet; this is the highest-risk implementation packet. Keep construction and characterization together; no unproved response function or contraction assumption may escape to a theorem premise.

### P14 — charge, Hardy, mass localization, and inner observation transfer

**Statement.** On late slices derive `|a(s)| ≤ C*M*` by annular mass integration; prove the endpoint-justified Hardy bound for the primitive. For b=ℒ*M*, derive `m(s,L)-m(s,b) ≤ C*(M*/ℒ+E)`, the late outer-mass lower bound, and `m(s,b) ≥ κ*M0/4` after choosing ℒ large, M0/L small, δ small. On a late interval of outer duration at most H*b prove `Eb ≤ C*E+C*H*(M*/ℒ³+E/ℒ²)`, with the unchanged inner-boundary measure and constants independent of H,ℒ.

**Deps:** S, P01, P02, P07, P08, P12, P13. **Source/use:** 1376–1489. **Freeze:** no; localization and flux transfer remain internal. Hardy's left endpoint term and the two lapse factors in Eb are explicit obligations.

### P15 — mass-ratio-independent boundary observation

**Statement.** For each κ>0,K≥1 there exist Cobs,δm>0, chosen before L,M0,c, such that on every contained regular cylinder with the geometric conditions and duration Cobs*L, `M0=m(0,L)>0` implies `E > δm*M0`, for every c.

**Deps:** S, P03, P07, P11, P12, P14. **Source/use:** 1152–1543, especially 1491–1543. **Freeze:** yes. Consume P11 at threshold epsilon_b=κ/(2*Aκ*ℒ) and at 2epsilon0; choose ℒ, then epsilon0, then δ, then Cobs. The dependence `(log ℒ)³/ℒ → 0` is proved, not assumed. The small-mass branch includes P13 through P14; the large-mass branch is P11. This is a case split within one proof, not an OR choice of alternative theorem routes.

### P16 — observation of the full shifted energy

**Statement.** There exists δE>0 depending only on κ,K such that on the same Cobs*L interval `E ≥ δE*Ec(0,L)` for every c, including zero initial mass/energy cases. The mass-dominated case consumes P15; the scalar-dominated case uses P10 and an internally obtained mass upper bound.

**Deps:** S, P03, P07, P08, P10, P15. **Source/use:** 1547–1587. **Freeze:** no additional frozen node: private corollary beneath P17, unless reuse later warrants it.

### P17 — intrinsic stabilization

**Statement.** With κ,K fixed there exist H>0, q∈(0,1), C>0 such that every full boundary interval of duration H*b satisfies `Qb(end) ≤ q*Qb(start)+C*b*TV(A_b)²`. Every subinterval satisfies `sqrt(Qb(end)) ≤ sqrt(Qb(start))+sqrt(b/2)*TV(A_b)`. Use the original u and dτ_b; constants precede all cylinder data. c is chosen internally as A at the start and disappears from the conclusion.

**Deps:** S, P03, P07, P08, P16. **Source/use:** 1589–1661 and 1693–1718. **Freeze:** yes, joint statement, so the same constants and energy convention serve full and partial intervals. Square-root regularization at Q=0 and variation invariance are internal.

### P18 — terminal-cone mass decay

**Statement.** With R(u)=r(u,0), M(u)=m(u,0), obtain `M(u)/R(u) → 0`, `M(u)/(-u) → 0` as u↑0, and M nonincreasing. Prove it from the finite terminal-cone integral and outward mass monotonicity: disjoint radial annuli with mu≥η/2 cannot each contribute a fixed positive integral amount.

**Deps:** S, P01, P02, P03. **Source/use:** 1720–1743. **Freeze:** yes. It is an internal theorem, not imported instability Lemma 2.

### P19 — small-exterior trace after waiting

**Statement.** On a contained cylinder with `mu ≤ epsilon` at every available exterior point r≥b and epsilon>0 sufficiently small, E52 and P06 imply `|P(u,v)| ≤ C*(r(u,v)/r(u0,v)+epsilon)` along backwards exterior rays. Prove `r(u0,v) ≥ b+ℓ*(u-u0)` at the boundary, the exact tangential A derivative identity, and, after original-coordinate waiting time b/(ℓ*epsilon), `TV(A_b) ≤ C*epsilon` on every subsequent boundary interval of duration at most H*b.

**Deps:** S, E410, E52, P01, P02, P03, P05, P06, P07. **Source/use:** 1745–1793. **Freeze:** no. Exterior smallness is a conditional local lemma premise supplied by P21, not a root hypothesis. H is the fixed constant ultimately furnished by P17; a parameterized interval bound can be developed before that value is chosen.

### P20 — energy iteration and final partial intervals

**Statement.** With P19's variation estimate and P17's constants, start after the waiting period, choose N(epsilon), and partition boundary time into H*b intervals. For sufficiently small epsilon, after N complete intervals obtain `Qb ≤ epsilon*b/8` throughout the remainder, including the last incomplete interval. Prove existence of partition times from strictly increasing continuous τ_b; constants and the smallness threshold are independent of the selected cylinder.

**Deps:** S, P03, P05, P07, P08, P17, P19. **Source/use:** 1716–1718 and 1795–1819. **Freeze:** no. P05 and P03 give the initial `Qb ≤ C*b`; no initial energy bound is added to the root.

### P21 — radius envelope and long cylinder selection

**Statement.** Conditional on failure of `MuDecay`, choose a fixed sufficiently small epsilon below the positive failure threshold and pass to a late subtriangle with terminal mu≤epsilon. Define the nonempty supremum b*(u) of radii of later points with mu>epsilon. Establish positivity, finiteness, monotonicity, right-continuity, `b*(u) ≤ 2M(u)/epsilon = o(-u)`, and exterior `mu ≤ epsilon` even at r=b*(u). For dyadic bn and attained first crossing times un, show un↑0, bn=o(-un), and arbitrarily large `(u(n+1)-un)/bn`. Select a contained cylinder `[un,u(n+1)] × [0,bn]` long enough for any prescribed waiting plus finite number of boundary intervals. After those intervals a point with r*>bn/2, t<u(n+1), mu>epsilon remains available, hence `m(t,bn)>epsilon*bn/4`.

**Deps:** S, P01, P02, P03, P07, P18. **Source/use:** 1821–1915. **Freeze:** yes; one selection lemma with a duration budget parameter and a late high-mass witness, rather than separately freezing each supremum fact. The duration parameter is universally given before choosing the cylinder; its actual value is supplied at R-decay by P19/P20. First crossing times need not be distinct.

### R-decay — frozen decay root

**Statement:** prove the existing proposition `ExtensionPrinciple.uniformly_bounded_blueshift_implies_mu_decay ui F`, with exactly its frozen binders. For every epsilon>0 choose `ui ≤ a < 0` and prove `mu F u v < epsilon` for all original-domain points with a<u. No absolute value or exclusion of v=0.

**Deps:** S, E410, E52, P03, P06, P18, P20, P21. **Source/use:** statement 119–128; contradiction 1886–1922. Supply the waiting and N budgets to P21, apply P20 at its retained witness, and contradict `epsilon*bn/4 < m ≤ Q ≤ epsilon*bn/8`. Reduce arbitrary epsilon to the smaller threshold needed by the internal argument. **Freeze:** already frozen. E51/E31 are absent from its dependency closure.

### P23 — translation and C¹ initial-alpha cutoff

**Statement.** Internally construct translated fields `F0(U,V)=F(U+ui,V+ui)` and `vstar=-ui>0`. Translate the punctured domain and fixed initial gauge with no rescaling of any first-order field. From the neighborhood datum construct a C¹ function a0 on `[0,∞)` equal to the translated alpha trace on `[0,vstar]`, using a cutoff supported within its available neighborhood. Prove the exact trace identity and datum regularity.

**Deps:** S, P01. **Source/use:** 1931–1945. **Freeze:** no. No seven-field initial-data ODE reconstruction; no globally given cutoff hypothesis.

### P24 — normalized solutions on all smaller closed triangles

**Statement.** For every 0<w<vstar, the translated original fields form `NormalizedC1Solution 0 (closedTriangle 0 w)` with the same extended a0 trace. Use compactness to obtain a finite lower bound for nu and a strictly positive lower bound for lambda separately on each such triangle. Restrict every derivative law correctly to the new slices. Prove `ConformalCompatibility` of the canonical positive square-root Ω recovery algebraically from signs; no independent C¹ Ω assumption. These compact bounds do not become uniform original-solution premises.

**Deps:** S, P01, P23. **Source/use:** 1946–1951 and standing regularity 86–98. **Freeze:** no. This may be developed independently of global estimates; signs and compactness suffice.

### P25 — discharge BV continuation input

**Statement.** R-decay, after translation, implies the exact `PastTriangleSmallness vstar F0` required by E51. Combine this with P23/P24 to supply every E51 argument and obtain some `w1>vstar` and G on the closed domain `closedTriangle 0 w1`, with the same a0. No agreement claim is made at this step.

**Deps:** S, E51, R-decay, P23, P24. **Source/use:** 1926–1929, 1951–1957. **Freeze:** no; explicit application node, never a proof of BV Theorem 5.1.

### P26 — intersection uniqueness, boundary continuity, and restriction back

**Statement.** For each 0<w<vstar, the smaller original closed development and G's larger closed development are admissible at base 0; supply the same C¹ a0 to E31 and obtain agreement on their intersection. Exhaustion proves agreement for V<vstar. For every regular point with V=vstar and U<vstar, construct an interior sequence and use continuity of all seven fields to obtain agreement there. Do not assert equality at the missing original endpoint. Choose `0<δ<w1-vstar`, restrict G to `closedTriangle 0 (vstar+δ)`, translate back, and obtain `NormalizedC1Solution ui (closedTriangle ui δ)` with `FieldsAgreeOnIntersection` as in the frozen Continuation conclusion. Restriction must transport the within-domain laws and class bounds as well as fields.

**Deps:** S, E31, P01, P23, P24, P25. **Source/use:** 1957–1963; precise smaller closed restriction is the approved interface realization of the paper's final continuation. **Freeze:** no. Continuity on the regular limiting boundary is an internal proof step, not an extension of the uniqueness black box.

### R-joint — frozen joint root

**Statement:** prove the existing `ExtensionPrinciple.uniformly_bounded_blueshift_and_continuation ui F` with exactly its frozen binders, returning `MuDecay ui F ∧ Continuation ui F`. Supply its shared input binders to R-decay, then P25/P26. The decay proposition is a proved predecessor, not a new premise.

**Deps:** S, E410, E52, E51, E31, R-decay, P26. **Source/use:** 119–131, 1924–1963. **Freeze:** already frozen.

## Economical freezing and execution

Proposed frozen nodes: **10 total**, comprising **2 existing roots and 8 new internal keystones**: P03, P05, P06, P11, P15, P17, P18, P21. All other named nodes are planning packets containing ordinary implementation lemmas or constructions. Do not freeze trivial algebra separately. P11 needs its quantitative orders jointly; P03/P06/P17 need joint conclusions to preserve shared constants. Future freezing requires complete Lean statements, source comparison, and user approval. This document gives mathematical planning statements only.

There are **27 proof-obligation nodes** (25 P-nodes plus 2 roots) and **5 input leaves** (S plus the four specified black boxes). P22 is deliberately unused: the endpoint contradiction belongs to R-decay, avoiding an extra frozen assembly lemma. Source-contract versions for proposed P-nodes are draft v1, anchored to this TeX hash; they have no manifest ownership or approved Lean ABI yet.

| Wave | Packet A | Packet B | Dependency/scheduling condition |
|---|---|---|---|
| 1 | P01, then P02 | — | Establish the shared derivative/integral API first. |
| 2 | P03 | P23 | Geometry and datum translation/cutoff are independent after foundations. |
| 3 | P04, then P05 | P07, then P08 | Scalar strip branch and boundary-chart/energy branch have separate files and common established geometry. |
| 4 | P06 | P09, then P10 | Weighted derivative/interpolation and collar/positive-kernel work are independent. |
| 5 | P18, then P21 | P11 | Terminal cone/selection and threshold observation are independent. |
| 6 | P19 | P12, then P13 | Trace waiting and small-mass Volterra branch are independent; keep H parameterized in P19. |
| 7 | P14 | P24 | Mass localization versus smaller-triangle normalization/compactness. |
| 8 | P15 | — | Discharge threshold, inner duration, and constant-choice obligations. |
| 9 | P16, then P17 | — | Full energy observation then intrinsic stabilization. |
| 10 | P20, then R-decay | — | Instantiate constants; iterate; consume selected cylinder; close exact epsilon conclusion. |
| 11 | P25, then P26 | — | Apply the two explicit BV inputs; boundary continuity; restriction/translation. |
| 12 | R-joint and final exact-target integration review | — | Assemble joint proposition without changing either frozen definition. |

**Estimate:** twelve proof waves, not twelve equal-duration sessions. Large packets P04, P10, P13, P14, and P21 may each need several bounded tasks; estimate 20–30 substantive task handoffs, and 14–18 waves if they need splitting or analytic prerequisites are absent. This is a dependency/scheduling estimate, not a promise of proof completion or wall-clock time. The observation branch is the critical path; spawning more agents cannot remove its sequential dependencies.

Later resource plan: use the orchestrator plus initially one proof writer; introduce a second only for the independent packets above. Normally **three concurrent agents total** suffice. A reviewer can replace an idle writer; do not add reviewers automatically. Keep the AGENTS.md cap of **six total concurrent AI agents including orchestrator/reviewers**, which is stricter than treating the user's six-subagent ceiling as permission for seven total. At most two proof-writing subagents are active; at most one build-intensive task runs. Workers request the build slot; all use `bash scripts/lake.sh` with its two-CPU policy. API exploration and source-only review may proceed while the build slot is occupied. The original planning stage used only the orchestrator. The review stage used the orchestrator and exactly two review-only subagents, with no child agents.

Start later bounded infrastructure tasks with the cheapest suitable worker (for example `gpt-6-luna` if its Lean performance is adequate); use a workhorse only when task difficulty warrants it. Reserve at most one stronger worker for a concrete, recorded obstruction, preferably replacing the blocked worker rather than adding concurrency. Model choice is a resource plan, not a mathematical dependency. No worker may turn an unproved predecessor into a root hypothesis, modify the frozen module, or add placeholders. Separate owned modules beneath the read-only interface; importing a definition of a target proposition does not supply its proof.

## Likely Mathlib prerequisites and ownership

These are API families to check against the already pinned local Mathlib, not verified theorem-name promises. No internet research, dependency update, or API proof experiment was undertaken for this plan.

| API family | Nodes | Expected work |
|---|---|---|
| Within derivatives, `ContDiffOn`, continuous partials, chain/product/quotient rules, FTC on compact intervals | P01,P02,P07,P08,P23,P24 | Prove slice restriction/unique-derivative conditions and distinguish boundary endpoints from interior calculus. |
| Nonnegative `lintegral`, Fatou, monotone convergence, integrability and `ENNReal.toReal` | P01,P03,P18 | Transfer the frozen extended-real integral to compact real integrals and to the terminal cone. |
| Exp/log, integrating factors, variation of constants | P03,P06,P19 | Continuous-coefficient scalar ODE estimates; local identities suffice, no BV equation proof. |
| `Mathlib/Analysis/ODE/Gronwall.lean`; integral Cauchy–Schwarz/Hölder | P04,P09,P11 | Weighted integrals and exact lapse weights; avoid strength beyond source premises. |
| Strict monotonicity, inverse/implicit-function calculus, compact extrema, uniform continuity | P04,P07,P21 | Boundary curves, running maxima and bootstrap continuity; local radius charts. |
| Bochner/interval integrals, Fubini on triangles, contraction/geometric series in function spaces | P10,P13 | Volterra existence and uniqueness, positivity, factorial iteration, weighted norms. |
| Elementary weighted integrals, powers/logarithmic asymptotics, Hardy inequality | P13,P14,P15 | The source includes a Hardy proof sketch; prove it internally if an exact suitable API is unavailable. The exact π moment evaluations can be replaced by proved upper bounds if they preserve all required constant scopes. |
| Total variation/bounded variation, monotone change of variables | P07,P17,P19,P20 | Prefer a reusable C¹ trace variation API; prove equality/invariance with the integral of the absolute derivative before using it. |
| Real suprema/infima, one-sided continuity, dyadic geometric sums, little-o/filter limits | P18,P21,R-decay | Supremum witnesses and attained thresholds; nonempty bounded sets; epsilon quantifiers. |
| Smooth cutoffs on open neighborhoods, compact positive minima, `Real.sqrt` | P23,P24,P26 | `Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean` is a possible cutoff entry point; Ω compatibility is algebraic and does not need an extra regularity premise. |

Safely independent work is identified by the two-packet waves. In particular P23/P24 need no scalar bootstrap, observation, or decay theorem; P18/P21 need no stabilization estimate; P06 and the collar/Volterra branch share foundations but neither consumes the other. Independent means separate files with a fixed common API and serialized builds, not permission to freeze incompatible constants or domain conventions. P19's conditional exterior premise is discharged at R-decay by P21; P11/P15's geometric cylinder premises are discharged by P03/P07.

## Coverage and source exclusions

The following range inventory covers named statements, their displayed estimates and substantive proof paragraphs. Labels inside each range belong to the indicated node(s); equations need not each be frozen.

| TeX lines / content | Disposition |
|---|---|
| 1–57 abstract/introduction/provenance | Context only; no independent imported theorem beyond the explicit BV leaves. |
| 58–117 notation, gauge, domains, datum, radial derivative | S,P01,P07,P23; frozen definition closure. |
| 119–147 main theorem, uniform focusing and terminal-integral comment | R-decay,R-joint,S,P03. |
| 149–216 strategy and constant scope | Roadmap/constant constraints for all nodes, no extra proof input. |
| 218–314 central energy definition, exact identity, dissipation | P08,P17. |
| 316–331 wave-map provenance | EXCLUDED: unused multiplier explicitly not used. |
| 332–365 C¹ sufficiency, axis limits, initial P derivative | P01,P02,P06; E52 remains explicit. |
| 366–375 AC counterexample/limitations | EXCLUDED: outside C¹ root closure. |
| 377–420 primitive/derived equations, B* | S,E410,P02,P03. |
| 422–505 geometric lemma and proof | P03,P07. |
| 508–710 scalar lemma, selected wedge, weighted energy, comparisons, Cauchy–Schwarz, width bootstrap, mass concentration | P04,P05. |
| 711–786 radial derivative lemma, differentiated transport, Duhamel, cubic interpolation | E52,P06. |
| 789–893 boundary measure, invariant integral, auxiliary chart, cylinder geometry | P07. |
| 895–935 ψ equations, shifted energy and balance | P02,P08. |
| 937–1028 collar lemma and weighted/Gronwall proof | P09. |
| 1030–1150 threshold lemma, quantitative orders, preliminary flux, Volterra positivity | P10,P11. |
| 1152–1240 uniform observation statement and preliminary small-E estimates | P12,P15. |
| 1241–1374 weak collar, weighted Volterra, age moment, W, R and derivative estimates | P13. |
| 1376–1489 charge estimate, Hardy, localization, mass bounds, inner flux | P14. |
| 1491–1543 inner threshold comparison, parameter choices, large mass case | P11,P15. |
| 1547–1587 full-energy observation corollary and proof | P10,P16. |
| 1589–1661 intrinsic Q recurrence, sqrt bound and proof | P08,P17. |
| 1665–1718 endpoint common bounds and invariant-time decay | P03,P05,P06,P07,P17,P20. |
| 1720–1743 limiting-cone mass proof | P18. |
| 1745–1793 exterior transport and waiting-time variation | E410,E52,P19. |
| 1795–1819 Q iteration and partial intervals | P20. |
| 1821–1915 envelope, right-continuity, crossings, long cylinder, high-mass witness | P21. |
| 1916–1922 final contradiction | R-decay. |
| 1924–1963 continuation application, translation, cutoff, compactness, uniqueness, regular-boundary continuity | E51,E31,P23,P24,P25,P26,R-joint. |
| 1966–2083 WCC discussion and bibliography | EXCLUDED: applications, perturbations, genericity, AC/BV criteria and global causal conclusions are outside these roots. Bibliographic citations identify provenance only. |

The appendix below inventories every TeX label mechanically. Unlabeled substantive paragraphs are covered by the range table and node records. Both reviewers checked the source inventory; the orchestrator corrected the weak-collar label ownership below. This remains proposal-level coverage, not certification of future Lean proofs.

## Risks and human judgment before launching

1. **Regular-axis and within-derivative bridge.** The frozen interface supplies within-slice laws even where a slice degenerates. Recover diagonal identities and continuous limiting radial expressions from interior calculus and local regularity; do not infer a unique ambient derivative from singleton membership. If an exact proof cannot justify a source axis assertion, record the precise obstruction and stop before revising anything.
2. **Radius chart and auxiliary extension.** Verify the required differentiability of the positive-derivative extension of t and the fixed-radius inverse under exactly the frozen C¹ class. The source asserts the extension but does not give its construction; P07 records this constructive bridge. SOURCE_GAP: the construction is omitted in the source, not an extra permitted assumption. The same applies to the cutoff construction in P23, whose existence is stated and whose details must be supplied internally.
3. **Weighted Volterra construction.** P13 is the highest risk. A norm bound is not itself a constructed unique resolvent with the needed derivative identities. Avoid freezing a meaningless W/R definition before those properties are proved. Every integral stays in the compact entered region; no values at the missing centre are consumed.
4. **Uniform constants.** The threshold orders and the ℒ/epsilon0/δ selection order are essential. Any dependence of observation constants on M0/L destroys the final argument. Keep the same scalar shift and chart when transferring to the smaller cylinder.
5. **Selection quantifiers.** b* is a real supremum, not necessarily attained. Its right-continuity and the equality-radius exterior bound use local (u,r) neighborhoods; the first-crossing construction uses infima, not strict monotonicity. Repeated un must be allowed. P21 must produce an actual late high-mass witness, not just a sup inequality.
6. **Continuity and boundary agreement.** BV uniqueness yields only actual domain-intersection agreement. The regular portion of V=vstar requires an explicit sequence/continuity argument before restriction and translation back. The original endpoint stays excluded.
7. **Skill publication mismatch.** The current approved manifest supplies byte hashes, not elaborated ABI hashes, and the roots are immutable proposition definitions in one module. A future machine-readable graph format must either support this approved freeze directly or receive a separately approved metadata adaptation. Do not mutate the frozen interface to satisfy a tool default.

**Human organizational ruling:** retain P21 as one joint duration-budget/high-mass-witness keystone, P11's threshold result and quantitative orders jointly, and P17's recurrence and partial-interval estimate jointly. Both reviewers found no precise defect in these groupings. These organizational questions are resolved; no new theorem premise is permitted. No new substantive source contradiction was established during this source-only review. The omitted chart-extension/cutoff constructions and the regular-axis bridge warrant scrutiny before exact intermediate statements are approved; if a worker finds a genuine insufficiency, it requires a precise mathematical ruling, not an assumption shortcut. No answer is required to save this planning proposal, and none authorizes proofs automatically.

## Self-review result and next gate

Self-review checked root names/bytes, all four explicit black boxes, dependency direction, the separation of conditional internal premises from root hypotheses, closed versus punctured domains, constant/witness scope, source coverage, and scheduling. The graph is acyclic and every proposed proof node reaches R-joint; the R-decay closure contains neither E51 nor E31. Internal estimates, cylinder selection, compactness, cutoff, translation and restriction have producers. All nodes remain PROPOSED as future Lean statements. Reviewer A supplied a per-node source-fidelity pass; Reviewer B supplied a full-closure topology/interface review with required planning corrections. Those corrections are reconciled below. Independent review of exact future intermediate Lean statements and formal database publication remain separate gates. This document is not launch approval.

Campaign fields: DRAFT_ANCHORS: 0 `DRAFT_SORRY` files; two frozen unproved proposition definitions remain at the manifest paths. UNREGISTERED_SORRIES: 0 introduced. DRAFT_IMPORT_VIOLATIONS: 0 introduced. SEALED_THIS_TURN: 0. Exactly two review-only agents were launched for the independent gate; neither launched a child. No proof agents or build tasks were launched, and no Lean or frozen metadata was edited.

## Mechanical label inventory

| Source label | TeX line | Owning nodes |
|---|---|---|
| `eq:est-notation` | 63 | S/P01/P07/P23 |
| `eq:est-alpha-prime` | 101 | S/P01/P07/P23 |
| `eq:alpha-prime-definition` | 105 | S/P01/P07/P23 |
| `thm:main` | 119 | S/P03/R-decay/R-joint |
| `eq:hypothesis` | 121 | S/P03/R-decay/R-joint |
| `eq:mu-limit` | 126 | S/P03/R-decay/R-joint |
| `sec:central-identity` | 218 | P08/P17 |
| `eq:central-Q` | 223 | P08/P17 |
| `eq:central-identity` | 230 | P08/P17 |
| `sec:estimates` | 377 | S/E410/P02/P03 |
| `eq:est-basic-geometry` | 385 | S/E410/P02/P03 |
| `eq:est-basic-mass` | 389 | S/E410/P02/P03 |
| `eq:est-basic-wave` | 394 | S/E410/P02/P03 |
| `eq:est-raychaudhuri` | 404 | S/E410/P02/P03 |
| `eq:est-radial-coefficients` | 408 | S/E410/P02/P03 |
| `eq:est-focusing-derivative` | 412 | S/E410/P02/P03 |
| `eq:est-full-focusing` | 417 | S/E410/P02/P03 |
| `lem:est-geometry` | 422 | P03/P07 |
| `eq:est-geometric-bounds` | 424 | P03/P07 |
| `eq:est-axis-gauge` | 429 | P03/P07 |
| `lem:est-scalar` | 508 | P04/P05 |
| `eq:est-scalar-bounds` | 510 | P04/P05 |
| `eq:est-selected-wedge` | 535 | P04/P05 |
| `eq:est-selected-energy` | 555 | P04/P05 |
| `eq:est-transverse-comparisons` | 589 | P04/P05 |
| `eq:est-lambda-comparison` | 621 | P04/P05 |
| `eq:est-critical-cauchy-schwarz` | 640 | P04/P05 |
| `eq:est-theta-comparison` | 656 | P04/P05 |
| `lem:pointwise` | 711 | E52/P06 |
| `eq:est-pointwise-conclusion` | 713 | E52/P06 |
| `eq:est-derivative-transport` | 728 | E52/P06 |
| `eq:est-derivative-duhamel-bound` | 752 | E52/P06 |
| `eq:est-radial-duhamel-integral` | 756 | E52/P06 |
| `sec:observation` | 790 | P07 |
| `eq:boundary-measure` | 803 | P07 |
| `eq:invariant-boundary-integral` | 813 | P07 |
| `eq:obs-geometry` | 859 | P07 |
| `eq:obs-field1` | 903 | P02/P08 |
| `eq:obs-field2` | 909 | P02/P08 |
| `eq:obs-boundary-energy` | 920 | P02/P08 |
| `eq:boundary-energy-derivative` | 925 | P02/P08 |
| `lem:collar` | 949 | P09 |
| `eq:collar-deficit` | 969 | P09 |
| `lem:threshold-observation` | 1030 | P10/P11 |
| `eq:threshold-observation` | 1034 | P10/P11 |
| `eq:threshold-orders` | 1040 | P10/P11 |
| `eq:preliminary-total-flux` | 1079 | P10/P11 |
| `eq:sideways-volterra` | 1114 | P10/P11 |
| `thm:uniform-mass-observation` | 1152 | P12/P15 |
| `eq:uniform-mass-observation` | 1156 | P12/P15 |
| `eq:obs-mass-upper` | 1185 | P12/P15 |
| `eq:obs-energy-lower` | 1190 | P12/P15 |
| `eq:boundary-coefficient` | 1216 | P12/P15 |
| `eq:charge-derivative` | 1234 | P12/P15 |
| `eq:primitive-bound` | 1238 | P12/P15 |
| `eq:weak-collar-bounds` | 1245 | P13 |
| `eq:weighted-volterra` | 1279 | P13 |
| `eq:age-moment` | 1291 | P13 |
| `eq:W-bounds` | 1312 | P13 |
| `eq:psi-decomposition` | 1320 | P13 |
| `eq:remainder-bound` | 1339 | P13 |
| `eq:psi-U-formula` | 1348 | P13 |
| `eq:h-formula` | 1351 | P13 |
| `eq:h-decomposition` | 1363 | P13 |
| `eq:psiU-estimate` | 1369 | P13 |
| `eq:charge-bound` | 1396 | P14 |
| `eq:primitive-hardy` | 1405 | P14 |
| `eq:outer-mass-small` | 1428 | P14 |
| `eq:late-mass-lower` | 1439 | P14 |
| `eq:tight-inner-mass` | 1445 | P14 |
| `eq:inner-energy-upper` | 1485 | P14 |
| `cor:full-energy-observation` | 1547 | P10/P16 |
| `eq:full-energy-observation` | 1550 | P10/P16 |
| `cor:intrinsic-stabilization` | 1590 | P08/P17 |
| `eq:Q-recurrence` | 1594 | P08/P17 |
| `eq:Q-square-root` | 1600 | P08/P17 |
| `eq:Q-work` | 1626 | P08/P17 |
| `sec:endpoint` | 1666 | P03/P05/P06/P07/P17/P20 |
| `eq:endpoint-bounds` | 1670 | P03/P05/P06/P07/P17/P20 |
| `eq:radius-axis-time` | 1683 | P03/P05/P06/P07/P17/P20 |
| `eq:endpoint-Q` | 1689 | P03/P05/P06/P07/P17/P20 |
| `eq:endpoint-decay` | 1702 | P03/P05/P06/P07/P17/P20 |
| `eq:endpoint-sqrt` | 1708 | P03/P05/P06/P07/P17/P20 |
| `eq:cone-mass` | 1742 | P18 |
| `eq:endpoint-derivative-equation` | 1759 | E410/E52/P19 |
| `eq:endpoint-input-derivative` | 1782 | E410/E52/P19 |
| `eq:endpoint-small-variation` | 1789 | E410/E52/P19 |
| `eq:endpoint-small-Q` | 1814 | P20 |
| `eq:endpoint-envelope` | 1836 | P21 |
| `eq:endpoint-long-interval` | 1879 | P21 |

Structural self-check: 27 proof nodes, 5 input leaves, 134 direct dependency edges, 90 labels mapped; no dangling edge or cycle; all proof nodes reach R-joint. Exact frozen hashes verified. This check does not certify source correctness or independent review.

## Independent review and reconciliation

Baseline reviewed: `7ff07d854c0f98a2b782e668ceb5a906a414c203463d35586cc444de9f38a488`. Reviewer A: `/root/review_a`, `gpt-6-luna` with high reasoning, source-faithfulness verdict PASS; raw report `dependency-graph-review-a.md`. Reviewer B: `/root/review_b`, the same model/effort, full-closure topology/interface verdict PASS WITH REQUIRED CORRECTIONS; raw report `dependency-graph-review-b.md`. They were fresh, independent of the writer and each other; neither extracted the graph, changed files, ran builds, wrote proofs, nor launched agents. Both reviewed only the authorized corpus.

Orchestrator reconciliation: remove P02 from P24's predecessor list (edge convention is consumer to prerequisite); add the per-edge evidence below; and assign proposed file ownership below. Compact restriction and canonical sqrt compatibility need standing signs and compact calculus, not P02's derived radial identities (TeX 1946–1951; interface 203–222). The weak-collar equation at TeX 1245 is assigned to P13, consistent with its statement and proof; its range starts at 1241 rather than 1251. The two raw reports describe the unchanged baseline and remain unedited. Reconciled graph has 134 edges. No mathematical hypothesis, conclusion, target or frozen bytes changed.

Review gate result: independent proposal reviews completed; required planning corrections reconciled and structurally checked by the orchestrator. The newly appended evidence and ownership records have not received a separate post-edit independent review. No automatic publication-linter pass is claimed, no new statement is frozen, and proof work still needs explicit authorization. The full workflow's exact intermediate-declaration review and database publication checks are not replaced by these proposal reviews.

## Direct edge evidence

Each EDGE record uses `consumer -> prerequisite`. TeX locators identify the consumer's use, not only the producer's proof. Interface locators identify explicit application signatures. For infrastructure/construction edges, the cited formula or assertion is the source obligation that needs the analytical API, not a claim that the paper supplies all implementation details. S edges consume only the listed relevant standing fields, not every member of the bookkeeping bundle. Observation edges to P03/P07 discharge geometric premises in original-solution applications; standalone observation statements retain only the source-local cylinder conditions and constants depending on κ,K.

| EDGE | Consumer use locator | Direct-use rationale |
|---|---|---|
| `P01 -> S` | TeX 58–98, 332–355 | Local C1 fields, centre, signs and primitive derivatives provide compact calculus and local axis limits; the finite nonnegative integral premise supplies conversion/exhaustion input. |
| `P02 -> P01` | TeX 399–412, 897–909 | Use within-domain product/quotient calculus, classical segment derivatives and their continuous limits for the displayed derived identities. |
| `P02 -> S` | TeX 379–412, 897–909 | Consume radius, mass, focusing, scalar and wave laws and positivity in deriving the displayed radial/logarithmic identities and psi equation. |
| `P03 -> P01` | TeX 464–484 | Continuity and integral exhaustion justify Fatou/monotone convergence; diagonal calculus identifies -nu=lambda on the regular axis. |
| `P03 -> P02` | TeX 457–462, 478–484 | Use the derived log(1-mu) transport identity and radial nu equation to obtain nondegeneracy and axis-to-radius comparisons. |
| `P03 -> S` | TeX 455–475 | Consume the fixed initial gauge, initial positivity and the same finite blueshift bound B in exponential estimates and terminal-cone exhaustion. |
| `P04 -> P01` | TeX 619–659, 665–680 | Use FTC, weighted integral calculus and compact uniform continuity to integrate comparisons and close the width bootstrap. |
| `P04 -> P02` | TeX 539–565, 584–659, 685–693 | Radial lapse/mass identities and the derived logarithmic transport law supply the wedge, ray energy and concentration contradiction. |
| `P04 -> P03` | TeX 535–565, 588–626 | Use fixed lambda and 1-mu bounds and terminal-cone blueshift when choosing the wedge and comparing coefficients uniformly. |
| `P04 -> S` | TeX 525–534, 570–590 | Use compact initial C1 bounds, radius gauge and primitive scalar/wave equations for strip comparison initial values. |
| `P05 -> E410` | TeX 701–709 | Integrate the explicit alpha-ratio u transport equation along incoming rays. |
| `P05 -> P03` | TeX 698–706 | The positive lambda lower bound converts theta control to T control and supplies uniform cone bounds. |
| `P05 -> P04` | TeX 685–700 | Consume the closed running-maximum bootstrap and radial concentration argument giving uniform theta. |
| `P05 -> S` | TeX 701–709 | Use the bounded initial alpha trace and finite complete integral bound in the alpha-ratio transport estimate. |
| `P06 -> E52` | TeX 728–757 | Use the imported weighted-alpha transport equation as the differential equation for variation of constants. |
| `P06 -> P01` | TeX 736–757, 765–784 | Use compact initial derivative boundedness and FTC on off-axis segments, with axis/zero limits. |
| `P06 -> P02` | TeX 759–784 | Use r*T_r=P-T and the radial mass law for local-interval cubic interpolation. |
| `P06 -> P03` | TeX 737–757, 776–784 | Use the common B propagator bound and kappa nondegeneracy for mass interpolation. |
| `P06 -> P05` | TeX 737–745, 759–764 | Bound scalar factors in the inhomogeneous transport term and choose the joint scalar/radial constant C0. |
| `P06 -> S` | TeX 736–757 | C1 initial alpha and gauge bound the initial weighted derivative; radius law identifies the Duhamel integral. |
| `P07 -> P01` | TeX 824–850 | Use inverse/chain calculus and compact extension construction for the auxiliary parameters and boundary derivative. |
| `P07 -> P03` | TeX 859–891, 1199–1211 | Transport the geometric ratio and time-to-axis assertions, with the same kappa,K, to entered rays and smaller boundaries. |
| `P07 -> S` | TeX 824–850 | Local field regularity, signs and radius equations give differentiable, strictly increasing radius-boundary parametrizations. |
| `P08 -> P01` | TeX 241–285, 925–935 | Use tangential differentiation, logarithm calculus and FTC to establish and integrate balances. |
| `P08 -> P02` | TeX 897–929 | Use derived radius-coordinate flux identities and psi derivatives in the boundary mass balance. |
| `P08 -> P07` | TeX 241–249, 803–818, 917–929 | Use v_b derivative and normalized boundary time, retaining the original-u lapse factor. |
| `P08 -> S` | TeX 241–285, 897–929 | Consume the primitive scalar and mass fluxes and signs in fixed-radius energy cancellations. |
| `P09 -> P01` | TeX 1001–1027 | FTC and weighted integral calculus support Cauchy-Schwarz and the differential Gronwall argument. |
| `P09 -> P02` | TeX 980–1004 | Use radial mass monotonicity and the radial log-lapse identity for collar coefficient bounds. |
| `P09 -> P07` | TeX 981–1000 | Outer normalized r_s=-1 and the entered-ray radius parametrization supply the travel-time comparison. |
| `P09 -> P08` | TeX 979–981, 1008–1027 | Use boundary mass balance to bound outer mass by Mplus and identify incoming/outgoing flux contributions. |
| `P09 -> S` | TeX 980–1027 | Use field signs and primitive ray flux equations in annular lapse and mass comparisons. |
| `P10 -> P01` | TeX 1110–1139 | Compact characteristic integration and continuity justify the sideways identity and convergent iteration. |
| `P10 -> P02` | TeX 1110–1119, 1136–1147 | Use the internally derived psi mixed equation and radial mass equation for positivity and its mass contradiction. |
| `P10 -> P07` | TeX 1120–1143 | Use the single normalized chart, stopped-ray compact region and lapse ratio to relate final radial integrals to boundary data. |
| `P10 -> S` | TeX 1107–1147 | Positivity of r, lambda, -nu and 1-mu controls the potential and mass signs. |
| `P11 -> P03` | TeX 1048–1083, 1120–1147 | Supplies kappa and axis-arrival/lapse constants in applications to original-solution cylinders; no full blueshift premise belongs in the standalone conditional lemma. |
| `P11 -> P07` | TeX 1085–1147 | Use cylinder duration, normalized boundary coordinates and geometric arrival bounds in both threshold cases. |
| `P11 -> P08` | TeX 1094–1106 | Boundary scalar/mass identities relate the measured observation integral to total incoming/outgoing flux. |
| `P11 -> P09` | TeX 1054–1083 | Use collar travel and deficit estimates to contradict 1-mu>=kappa under too little total flux. |
| `P11 -> P10` | TeX 1107–1147 | Consume the positive sideways kernel argument for the large initial scalar-value case. |
| `P11 -> S` | TeX 1047–1083, 1140–1147 | Use signs and the primitive mass-law inputs inside the local flux contradiction. |
| `P12 -> P02` | TeX 1184–1188, 1199–1211 | Use radial monotonicity and radial lapse integration for mass control and entered-ray geometry. |
| `P12 -> P07` | TeX 1199–1240 | The entered-ray chart gives gamma, gamma-prime bounds and the change of variables in a-prime control. |
| `P12 -> P08` | TeX 1183–1197 | Integrate the shifted energy balance to get mass upper and energy lower bounds. |
| `P12 -> P10` | TeX 1171–1182 | Large initial psi contradicts the small-E assumption by positive-kernel mass amplification. |
| `P12 -> S` | TeX 1185–1195, 1223–1240 | Use sign/nondegeneracy and continuous traces for local energy bounds and boundary coefficient derivatives. |
| `P13 -> P01` | TeX 1273–1373 | Use weighted integral calculus, continuity and differentiation of integral limits in resolvent/derivative construction. |
| `P13 -> P02` | TeX 1248–1260, 1345–1373 | Radial lapse identities give weak-collar coefficients; derived psi equation yields derivative formulas. |
| `P13 -> P07` | TeX 1261–1276 | Use entered-ray chart and boundary-normalized r_s,r_t to keep the operator region invariant. |
| `P13 -> P10` | TeX 1261–1269, 1322–1352 | Use the sideways integral identity as the exact equation for W, the remainder and derivative representations. |
| `P13 -> P12` | TeX 1241–1260, 1327–1341 | Use the common mass bound Mstar, charge derivative bound and primitive bound in weighted remainder estimates. |
| `P13 -> S` | TeX 1241–1269 | Use local regularity and signs to integrate potential coefficients on the weak collar. |
| `P14 -> P01` | TeX 1405–1420, 1467–1489 | Use endpoint-aware Hardy integration by parts and boundary change of variables. |
| `P14 -> P02` | TeX 1388–1400, 1423–1430 | Integrate the radial mass law to bound the charge and annular mass difference. |
| `P14 -> P07` | TeX 1455–1484 | Use the unchanged inner-boundary measure and the exact ds/dt relation on r=b. |
| `P14 -> P08` | TeX 1431–1443 | The shifted energy definition and lower balance relate outer mass to energy minus the scalar term. |
| `P14 -> P12` | TeX 1398–1417, 1431–1449 | Use E<=delta*M0, the primitive bound, Mstar=A*M0 and lower shifted energy. |
| `P14 -> P13` | TeX 1376–1400, 1423–1430, 1472–1489 | Consume W/remainder/psi derivative estimates to localize mass and transfer the inner observation integral. |
| `P14 -> S` | TeX 1388–1400, 1434–1449 | Use mass/nondegeneracy signs in annular lower bounds and late retained mass. |
| `P15 -> P03` | TeX 1495–1500, 1535–1543 | Discharges common geometric kappa,K assumptions when applying the conditional observation theorem to original-solution cylinders. |
| `P15 -> P07` | TeX 1495–1505, 1525–1533 | Use invariant inner boundary duration and contained smaller-cylinder geometry, without rechoosing the chart. |
| `P15 -> P11` | TeX 1491–1518, 1535–1543 | Use the inner epsilon_b threshold and its orders, then the large-M0/L threshold case. |
| `P15 -> P12` | TeX 1519–1533 | Use the small-E contradiction setup and Mstar=A*M0 in choosing ell-script,epsilon0,delta in the source order. |
| `P15 -> P14` | TeX 1491–1520 | Consume retained inner mass and inner-energy upper estimate to contradict the threshold observation lower bound. |
| `P15 -> S` | TeX 1491–1543 | Use mass signs and the cylinder solution equations only as standing local data; no global scalar or blueshift bound enters the observation constants. |
| `P16 -> P03` | TeX 1556–1561, 1576–1585 | Discharges kappa,K geometry at the full-energy observation application; logarithmic comparisons use kappa. |
| `P16 -> P07` | TeX 1570–1585 | Use normalized boundary duration and entered-ray geometry in the scalar-dominated case. |
| `P16 -> P08` | TeX 1556–1565 | Relate Ec to M0 or psi squared and integrate its balance for the internal mass upper bound. |
| `P16 -> P10` | TeX 1569–1585 | Use positive-kernel amplification from the large scalar boundary value. |
| `P16 -> P15` | TeX 1556–1561 | Mass-dominated case uses the uniform mass observation lower bound. |
| `P16 -> S` | TeX 1556–1585 | Use mass signs and scalar shift data, covering zero-energy/mass and scalar-dominated cases. |
| `P17 -> P03` | TeX 1591–1598, 1654–1659 | Discharges common geometry for original-solution applications; all recurrence constants remain functions only of kappa,K. |
| `P17 -> P07` | TeX 1606–1618, 1695–1718 | Transport normalized-time estimates and variation to original u with d-tau boundary measure. |
| `P17 -> P08` | TeX 1620–1659 | Consume the intrinsic exact balance and Q>=b*T^2/2; regularize square roots at Q=0. |
| `P17 -> P16` | TeX 1606–1618 | Choose c=A at interval start so shifted initial energy equals Q; obtain the quantitative dissipation lower bound. |
| `P17 -> S` | TeX 1620–1659 | Use signs and scalar boundary identities in dissipation and square-root estimates. |
| `P18 -> P01` | TeX 1720–1740 | Use terminal-cone change of variables and disjoint-annulus integral exhaustion. |
| `P18 -> P02` | TeX 1729–1743 | Use m_u<=0 and radial/outward mass monotonicity for each annular mu lower bound. |
| `P18 -> P03` | TeX 1720–1729, 1742–1743 | Consume the finite terminal-cone integral and R comparable to -u to deduce both small-o conclusions. |
| `P18 -> S` | TeX 1720–1743 | Use radius and mass laws/signs on v=0 to change variables and identify outward monotonicity. |
| `P19 -> E410` | TeX 1780–1788 | Supply the null-u alpha-ratio term in the tangential fixed-radius A derivative identity. |
| `P19 -> E52` | TeX 1749–1777 | Supply the differentiated transport equation on the backwards exterior ray. |
| `P19 -> P01` | TeX 1769–1789 | Use characteristic integration and C1 total-variation/absolute-derivative integration on boundary intervals. |
| `P19 -> P02` | TeX 1772–1788 | Use r_u=nu calculus and radial A derivative relation to identify the Duhamel integral and boundary chain rule. |
| `P19 -> P03` | TeX 1776–1789 | Use common propagator bound, kappa and -nu>=ell to prove the waiting-time lower radius estimate. |
| `P19 -> P05` | TeX 1762–1768 | Bound scalar factors in the differentiated transport source term uniformly. |
| `P19 -> P06` | TeX 1762–1777 | Use cubic interpolation to improve the inhomogeneous term to C*mu and the uniform initial P bound. |
| `P19 -> P07` | TeX 1780–1789 | Use the boundary curve derivative and d-tau measure for the trace variation estimate. |
| `P19 -> S` | TeX 1764–1789 | Use radius transport and the complete blueshift bound in exterior-ray variation of constants. |
| `P20 -> P03` | TeX 1716–1718, 1795–1819 | Use geometric nondegeneracy, finite boundary-time inversion and kappa in the initial Q upper bound. |
| `P20 -> P05` | TeX 1716–1718 | The scalar T bound supplies initial Q<=C*b together with nondegeneracy. |
| `P20 -> P07` | TeX 1795–1801 | Use continuous strictly increasing boundary time to choose full H*b intervals and a final remainder. |
| `P20 -> P08` | TeX 1716–1718, 1802–1819 | Use the intrinsic energy definition and positivity throughout the iteration. |
| `P20 -> P17` | TeX 1795–1819 | Consume both recurrence for complete intervals and square-root bound on partial intervals. |
| `P20 -> P19` | TeX 1795–1819 | Supply C*epsilon variation after waiting, producing the epsilon-squared forcing and remainder bound. |
| `P20 -> S` | TeX 1795–1819 | Use continuous original-domain boundary traces and nonnegative intrinsic energy while partitioning the available cylinder. |
| `P21 -> P01` | TeX 1841–1887 | Use local coordinate continuity, supremum/infimum and one-sided continuity calculus for attained crossings and summable dyadic durations. |
| `P21 -> P02` | TeX 1834–1837, 1911–1915 | Use radial mass and terminal-time monotonicity for the envelope and late high-mass lower bound. |
| `P21 -> P03` | TeX 1891–1902 | Use R>=ell*(-u), decreasing R and -nu>=ell to ensure cylinder containment and bound original-coordinate durations. |
| `P21 -> P07` | TeX 1841–1858, 1891–1908 | Use local (u,r) neighborhoods and boundary-time curves for equality-radius exterior smallness and the duration budget. |
| `P21 -> P18` | TeX 1828–1839, 1872–1895 | Use terminal-cone mu smallness and M=o(-u) for late localization and arbitrarily long dyadic intervals. |
| `P21 -> S` | TeX 1825–1858 | Use the failure assumption locally, signs and centre continuity for a nonempty bounded bad-radius set away from axis and limiting boundary. |
| `R-decay -> E410` | TeX 1916–1922; through P20/P19 and P05 | Pass the explicit transport law to internal producers; no additional hypothesis is introduced. |
| `R-decay -> E52` | TeX 1916–1922; through P20/P19 and P06 | Pass the explicit differentiated law to the derivative/interpolation and trace-waiting producers. |
| `R-decay -> P03` | TeX 1891–1902 | Use ell and radius bounds to fit waiting and complete intervals in the chosen original-coordinate cylinder. |
| `R-decay -> P06` | TeX 1825–1827, 1897–1902 | Supply the common derivative/interpolation constants used to choose the admissible epsilon and waiting budget. |
| `R-decay -> P18` | TeX 1828–1839 | Supply late terminal-cone smallness and mass decay to the cylinder-selection application. |
| `R-decay -> P20` | TeX 1916–1922 | At the selected late witness consume Q<=epsilon*b/8, including incomplete intervals. |
| `R-decay -> P21` | TeX 1904–1915 | Supply the same selected cylinder, exterior smallness, sufficient duration and m(t,b)>epsilon*b/4 witness. |
| `R-decay -> S` | TeX 1825–1922 | Open exactly the frozen standing binders and argue by failure of its epsilon-tail conclusion. |
| `P23 -> P01` | TeX 1933–1945 | Use derivative-preserving translation and smooth cutoff/gluing calculus for a C1 half-line datum. |
| `P23 -> S` | TeX 1933–1945 | Use ui<0, fixed gauge and the C1 neighborhood extension of the initial alpha trace. |
| `P24 -> P01` | TeX 1946–1951 | Use compact minima/finite bounds and within-derivative restriction; no derived radial mass or lapse identity is needed. |
| `P24 -> P23` | TeX 1946–1951 | Supply the translated original fields, base-zero gauge and extended matching alpha datum. |
| `P24 -> S` | TeX 1946–1951; interface 203–222 | Restrict existing C1 fields, centre, signs, gauge and ten laws; signs imply canonical positive-root conformal compatibility. |
| `P25 -> E51` | TeX 1951–1957; interface 247–255 | Apply the explicit continuation input after supplying its half-line datum, trace, all smaller solutions and past-triangle smallness. |
| `P25 -> P23` | TeX 1941–1945, 1951–1957 | Supply the C1 half-line datum and initial alpha agreement required by E51. |
| `P25 -> P24` | TeX 1946–1951 | Supply every normalized smaller closed-triangle solution consumed by E51. |
| `P25 -> R-decay` | TeX 1926–1929, 1951–1956 | Translate the proved epsilon-tail conclusion to the exact PastTriangleSmallness premise. |
| `P25 -> S` | TeX 1951–1957; interface 247–255 | Use ui<0 so translated vstar>0 and pass the frozen local standing data to producers. |
| `P26 -> E31` | TeX 1959–1961; interface 260–266 | Apply uniqueness only to admissible base-zero closed developments with the same C1 alpha datum. |
| `P26 -> P01` | TeX 1960–1963 | Use continuity sequences for the limiting boundary and derivative/domain restriction on the smaller extended closed triangle. |
| `P26 -> P23` | TeX 1959–1963 | Supply the common alpha datum and field translation/back-translation identities. |
| `P26 -> P24` | TeX 1959–1961 | Supply each smaller original normalized closed development and its matching datum for uniqueness. |
| `P26 -> P25` | TeX 1957–1963; interface 268–273 | Supply G on closedTriangle 0 w1 with w1>vstar, enabling strict smaller closed restriction beyond the original endpoint. |
| `P26 -> S` | TeX 1959–1963 | Use original-domain continuity at regular limiting-cone points and ui<0 for translation back. |
| `R-joint -> E31` | TeX 1959–1963; through P26 | Pass the existing intersection uniqueness input to its application producer. |
| `R-joint -> E410` | TeX 1924–1963; through R-decay | Pass the existing transport input to the decay proof; do not assume decay. |
| `R-joint -> E51` | TeX 1957–1963; through P25/P26 | Pass the existing continuation black box to its application producer. |
| `R-joint -> E52` | TeX 1924–1963; through R-decay | Pass the existing differentiated transport input to the decay proof. |
| `R-joint -> P26` | TeX 1959–1963; interface 270–273 | Consume the translated/restricted extension witness and intersection agreement for the second conjunct. |
| `R-joint -> R-decay` | TeX 1926–1929, 1951–1956 | Consume the proved exact frozen decay proposition for the first conjunct and continuation smallness. |
| `R-joint -> S` | TeX 119–131, 1924–1963 | Open exactly the frozen joint standing binders and assemble decay with continuation. |

## Proposed file ownership for later authorized tasks

No files below are created by this plan. Each row is one exclusive writer lease, held only during its assigned packet and returned to the orchestrator at handoff. Rows shared by two nodes are sequential work by the same leaseholder, never concurrent edits. Each worker brief must name its exact row and allowed predecessors; a worker may read established predecessor modules but may edit no other row, the frozen interface, manifest, top-level import or graph. The orchestrator alone owns graph/ledger integration and the global serialized two-CPU build slot. Separate rows in each wave permit concurrent source/API work; compilation is serialized. No shared helper-file edits are permitted without a new orchestrator assignment.

| Owned node(s) | Exclusive implementation path proposal |
|---|---|
| P01 | `ExtensionPrinciple/Internal/BasicCalculus.lean` |
| P02 | `ExtensionPrinciple/Internal/ReducedIdentities.lean` |
| P03 | `ExtensionPrinciple/Internal/Geometry.lean` |
| P04, P05 | `ExtensionPrinciple/Internal/ScalarBounds.lean` |
| P06 | `ExtensionPrinciple/Internal/RadialInterpolation.lean` |
| P07 | `ExtensionPrinciple/Internal/CylinderChart.lean` |
| P08 | `ExtensionPrinciple/Internal/BoundaryEnergy.lean` |
| P09 | `ExtensionPrinciple/Internal/Collar.lean` |
| P10 | `ExtensionPrinciple/Internal/VolterraComparison.lean` |
| P11 | `ExtensionPrinciple/Internal/ThresholdObservation.lean` |
| P12 | `ExtensionPrinciple/Internal/SmallMassSetup.lean` |
| P13 | `ExtensionPrinciple/Internal/WeightedVolterra.lean` |
| P14 | `ExtensionPrinciple/Internal/MassLocalization.lean` |
| P15 | `ExtensionPrinciple/Internal/UniformObservation.lean` |
| P16 | `ExtensionPrinciple/Internal/FullEnergyObservation.lean` |
| P17 | `ExtensionPrinciple/Internal/Stabilization.lean` |
| P18 | `ExtensionPrinciple/Internal/TerminalCone.lean` |
| P19 | `ExtensionPrinciple/Internal/TraceVariation.lean` |
| P20 | `ExtensionPrinciple/Internal/CylinderDecay.lean` |
| P21 | `ExtensionPrinciple/Internal/CylinderSelection.lean` |
| P23 | `ExtensionPrinciple/Internal/InitialDataExtension.lean` |
| P24 | `ExtensionPrinciple/Internal/CompactRestrictions.lean` |
| P25, P26 | `ExtensionPrinciple/Internal/Continuation.lean` |
| R-decay | `ExtensionPrinciple/Internal/Decay.lean` |
| R-joint | `ExtensionPrinciple/Internal/Main.lean` |

These are provider/helper paths only, not newly frozen statement paths. Exact names, module boundaries and any future keystone declaration files require review before assignment; freezing remains a distinct user-approved stage. The current two frozen exports remain unchanged and read-only.
