import Mathlib

/-!
# Unproved statement interface

Concrete interfaces for the latest source and user-approved statement corrections. Global field representatives support
Mathlib calculus; every law, derivative, trace, integral and agreement is scoped to
an explicit domain. No assertion gives the original solution a value at its missing
endpoint. The two final declarations are propositions, not proved theorems.
-/

noncomputable section
namespace ExtensionPrinciple

abbrev Point := ℝ × ℝ
abbrev ScalarField := ℝ → ℝ → ℝ

/-- Which future boundary faces are present. -/
inductive FutureBoundary
  | punctured | closed
  deriving DecidableEq

structure TriangleDomain where
  initial : ℝ
  endpoint : ℝ
  future : FutureBoundary

namespace TriangleDomain

def points (D : TriangleDomain) : Set Point :=
  {p | D.initial ≤ p.1 ∧ p.1 ≤ p.2 ∧
    match D.future with
    | .punctured => p.1 < D.endpoint ∧ p.2 ≤ D.endpoint
    | .closed => p.1 ≤ D.endpoint ∧ p.2 ≤ D.endpoint}

def offAxis (D : TriangleDomain) : Set Point := D.points ∩ {p | p.1 < p.2}
def uSlice (D : TriangleDomain) (v : ℝ) : Set ℝ := {u | (u, v) ∈ D.points}
def vSlice (D : TriangleDomain) (u : ℝ) : Set ℝ := {v | (u, v) ∈ D.points}
def initialLabels (D : TriangleDomain) : Set ℝ := D.vSlice D.initial

end TriangleDomain

def puncturedTriangle (a b : ℝ) : TriangleDomain := ⟨a, b, .punctured⟩
def originalTriangle (ui : ℝ) : TriangleDomain := puncturedTriangle ui 0
def closedTriangle (a b : ℝ) : TriangleDomain := ⟨a, b, .closed⟩

/-- Closed BV domains of development in the triangular specialization. -/
def AdmissibleDevelopmentDomain (a : ℝ) (D : TriangleDomain) : Prop :=
  ∃ b : ℝ, a < b ∧ D = closedTriangle a b

structure FieldValues where
  r : ℝ
  m : ℝ
  phi : ℝ
  lambda : ℝ
  nu : ℝ
  theta : ℝ
  zeta : ℝ

/-- Ambient representatives. Values outside a specified domain are not solution data. -/
structure NullFields where
  r : ScalarField
  m : ScalarField
  phi : ScalarField
  lambda : ScalarField
  nu : ScalarField
  theta : ScalarField
  zeta : ScalarField

def values (F : NullFields) (u v : ℝ) : FieldValues :=
  ⟨F.r u v, F.m u v, F.phi u v, F.lambda u v, F.nu u v, F.theta u v, F.zeta u v⟩

/-- Restriction exposes only points of the stated domain, including its boundary policy. -/
def fieldRestriction (F : NullFields) (D : TriangleDomain) : D.points → FieldValues :=
  fun p => values F p.val.1 p.val.2

def FieldsAgreeOn (F G : NullFields) (S : Set Point) : Prop :=
  ∀ p ∈ S, values F p.1 p.2 = values G p.1 p.2

def FieldsAgreeOnIntersection (D E : TriangleDomain) (F G : NullFields) : Prop :=
  FieldsAgreeOn F G (D.points ∩ E.points)

/-- Axis zero is the manuscript's prescribed value; formulas are consumed only on-domain. -/
def mu (F : NullFields) (u v : ℝ) : ℝ :=
  if u = v then 0 else 2 * F.m u v / F.r u v

def alpha (F : NullFields) (u v : ℝ) : ℝ := F.lambda u v * F.phi u v + F.theta u v
def alphaRatio (F : NullFields) (u v : ℝ) : ℝ := alpha F u v / F.lambda u v
def scalarRatio (F : NullFields) (u v : ℝ) : ℝ := F.theta u v / F.lambda u v

/-- Within-domain differentiation avoids dependence on arbitrary ambient extensions. -/
def radialDerivative (D : TriangleDomain) (F : NullFields) (f : ScalarField)
    (u v : ℝ) : ℝ := derivWithin (f u) (D.vSlice u) v / F.lambda u v

def weightedAlphaDerivative (D : TriangleDomain) (F : NullFields) (u v : ℝ) : ℝ :=
  F.r u v * radialDerivative D F (alphaRatio F) u v

def focusingCoefficient (F : NullFields) (u v : ℝ) : ℝ :=
  mu F u v * F.lambda u v * F.nu u v / ((1 - mu F u v) * F.r u v)

def blueshiftDensity (F : NullFields) (u v : ℝ) : ℝ :=
  mu F u v * (-F.nu u v) / ((1 - mu F u v) * F.r u v)

/-- Canonical positive-root recovery, including the regular-axis formula. -/
def omegaSquared (F : NullFields) (u v : ℝ) : ℝ :=
  -4 * F.nu u v * F.lambda u v / (1 - mu F u v)

def omega (F : NullFields) (u v : ℝ) : ℝ := Real.sqrt (omegaSquared F u v)

/-- Coordinate metric in (u,v,angular latitude,angular longitude).
The angular coordinate chart is used away from its poles and the regular axis. -/
def metricCoefficients (F : NullFields) (u v angularLatitude : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -(omega F u v)^2 / 2
    else if i = 2 ∧ j = 2 then (F.r u v)^2
    else if i = 3 ∧ j = 3 then (F.r u v)^2 * (Real.sin angularLatitude)^2
    else 0

/-- Boundary-aware C¹ regularity, without bounds uniform at an excluded endpoint. -/
def C1On (D : TriangleDomain) (f : ScalarField) : Prop :=
  ContDiffOn ℝ 1 (fun p : Point => f p.1 p.2) D.points

def LocalC1Fields (D : TriangleDomain) (F : NullFields) : Prop :=
  C1On D F.lambda ∧ C1On D F.nu ∧ C1On D F.phi ∧ C1On D F.theta ∧ C1On D F.zeta

def RegularCentre (D : TriangleDomain) (F : NullFields) : Prop :=
  ContinuousOn (fun p : Point => F.r p.1 p.2) D.points ∧
  ContinuousOn (fun p : Point => F.m p.1 p.2) D.points ∧
  ContinuousOn (fun p : Point => mu F p.1 p.2) D.points ∧
  (∀ u : ℝ, (u, u) ∈ D.points →
    F.r u u = 0 ∧ F.m u u = 0 ∧ F.theta u u = 0 ∧ F.zeta u u = 0) ∧
  (∀ p ∈ D.offAxis, 0 < F.r p.1 p.2)

def InitialGauge (a : ℝ) (D : TriangleDomain) (F : NullFields) : Prop :=
  D.initial = a ∧
  ∀ v ∈ D.initialLabels, F.r a v = (v - a) / 2 ∧ F.lambda a v = 1 / 2

def UntrappedSigns (D : TriangleDomain) (F : NullFields) : Prop :=
  ∀ p ∈ D.points,
    0 < F.lambda p.1 p.2 ∧ F.nu p.1 p.2 < 0 ∧
    0 ≤ mu F p.1 p.2 ∧ mu F p.1 p.2 < 1

/-- A genuine neighborhood extension of the initial trace, not C² data. -/
def C1InitialAlphaOnNeighborhood (ui : ℝ) (F : NullFields) : Prop :=
  ∃ (O : Set ℝ) (a0 : ℝ → ℝ), IsOpen O ∧ Set.Icc ui 0 ⊆ O ∧
    ContDiffOn ℝ 1 a0 O ∧ ∀ v ∈ Set.Icc ui 0, alpha F ui v = a0 v

def HasULaw (D : TriangleDomain) (f rhs : ScalarField) (S : Set Point) : Prop :=
  ∀ p ∈ S, HasDerivWithinAt (fun u => f u p.2) (rhs p.1 p.2) (D.uSlice p.2) p.1

def HasVLaw (D : TriangleDomain) (f rhs : ScalarField) (S : Set Point) : Prop :=
  ∀ p ∈ S, HasDerivWithinAt (f p.1) (rhs p.1 p.2) (D.vSlice p.1) p.2

/-- Radius derivatives include the regular axis; singular quotient laws do not. -/
def RadiusULaw (D : TriangleDomain) (F : NullFields) : Prop := HasULaw D F.r F.nu D.points
def RadiusVLaw (D : TriangleDomain) (F : NullFields) : Prop := HasVLaw D F.r F.lambda D.points
def ScalarULaw (D : TriangleDomain) (F : NullFields) : Prop :=
  HasULaw D F.phi (fun u v => F.zeta u v / F.r u v) D.offAxis

def ScalarVLaw (D : TriangleDomain) (F : NullFields) : Prop :=
  HasVLaw D F.phi (fun u v => F.theta u v / F.r u v) D.offAxis

def LambdaULaw (D : TriangleDomain) (F : NullFields) : Prop :=
  HasULaw D F.lambda (focusingCoefficient F) D.offAxis

def NuVLaw (D : TriangleDomain) (F : NullFields) : Prop :=
  HasVLaw D F.nu (focusingCoefficient F) D.offAxis

def MassULaw (D : TriangleDomain) (F : NullFields) : Prop :=
  HasULaw D F.m (fun u v => (1 - mu F u v) * (F.zeta u v)^2 / (2 * F.nu u v)) D.offAxis

def MassVLaw (D : TriangleDomain) (F : NullFields) : Prop :=
  HasVLaw D F.m (fun u v => (1 - mu F u v) * (F.theta u v)^2 / (2 * F.lambda u v)) D.offAxis

def ThetaULaw (D : TriangleDomain) (F : NullFields) : Prop :=
  HasULaw D F.theta (fun u v => -F.lambda u v * F.zeta u v / F.r u v) D.offAxis

def ZetaVLaw (D : TriangleDomain) (F : NullFields) : Prop :=
  HasVLaw D F.zeta (fun u v => -F.nu u v * F.theta u v / F.r u v) D.offAxis

/-- Explicit input: BV p.1164 (4.10a). No proof is supplied. -/
def AlphaRatioULaw (D : TriangleDomain) (F : NullFields) : Prop :=
  HasULaw D (alphaRatio F)
    (fun u v => -mu F u v * F.nu u v / ((1 - mu F u v) * F.r u v) * scalarRatio F u v)
    D.offAxis

/-- Explicit input: BV p.1173 (5.2), with existence of the mixed transport derivative. -/
def WeightedAlphaDerivativeULaw (D : TriangleDomain) (F : NullFields) : Prop :=
  HasULaw D (weightedAlphaDerivative D F)
    (fun u v => F.nu u v / F.r u v * (1 - 2 * mu F u v / (1 - mu F u v)) *
      weightedAlphaDerivative D F u v -
      F.nu u v / ((1 - mu F u v) * F.r u v) * scalarRatio F u v *
        ((scalarRatio F u v)^2 - 3 * mu F u v)) D.offAxis

/-- Primitive reduced Einstein–scalar equations, expanded into ten laws. -/
def PrimitiveFieldEquations (D : TriangleDomain) (F : NullFields) : Prop :=
  RadiusULaw D F ∧ RadiusVLaw D F ∧ ScalarULaw D F ∧ ScalarVLaw D F ∧
  LambdaULaw D F ∧ NuVLaw D F ∧ MassULaw D F ∧ MassVLaw D F ∧
  ThetaULaw D F ∧ ZetaVLaw D F

/-- Algebraic compatibility of canonical Ω recovery with positivity and Hawking mass.
No extra C¹ Ω premise is imposed: the source lists C¹ regularity of the five
first-order fields, not a separate conformal-factor assumption. The coordinate
metric is the literal `metricCoefficients` definition, not an opaque witness. -/
def ConformalCompatibility (D : TriangleDomain) (F : NullFields) : Prop :=
  (∀ p ∈ D.points, 0 < omega F p.1 p.2 ∧
    (omega F p.1 p.2)^2 = omegaSquared F p.1 p.2) ∧
  (∀ p ∈ D.offAxis,
    1 - mu F p.1 p.2 = -4 * F.nu p.1 p.2 * F.lambda p.1 p.2 / (omega F p.1 p.2)^2)

/-- BV p.1157 C¹-class bounds on the stated domain. Real witnesses are finite;
these are not assumptions on the original punctured solution. On each smaller
closed triangle they must be obtained internally from continuity and compactness. -/
def BVC1ClassBounds (D : TriangleDomain) (F : NullFields) : Prop :=
  (∃ lowerNu : ℝ, ∀ p ∈ D.points, lowerNu ≤ F.nu p.1 p.2) ∧
  (∃ lowerLambda : ℝ, 0 < lowerLambda ∧
    ∀ p ∈ D.points, lowerLambda ≤ F.lambda p.1 p.2)

/-- Includes the BV C¹-class bounds, but no (4.10a), (5.2), paper-specific
estimate, or continuation theorem is hidden here. -/
def NormalizedC1Solution (a : ℝ) (D : TriangleDomain) (F : NullFields) : Prop :=
  LocalC1Fields D F ∧ BVC1ClassBounds D F ∧ RegularCentre D F ∧ InitialGauge a D F ∧
  UntrappedSigns D F ∧ PrimitiveFieldEquations D F ∧ ConformalCompatibility D F

def C1OnClosedSubtriangle (F : NullFields) (w : ℝ) : Prop :=
  NormalizedC1Solution 0 (closedTriangle 0 w) F

def HasInitialAlpha (D : TriangleDomain) (F : NullFields) (a0 : ℝ → ℝ) : Prop :=
  ∀ v ∈ D.initialLabels, alpha F D.initial v = a0 v

def C1DatumOnHalfLine (a0 : ℝ → ℝ) : Prop := ContDiffOn ℝ 1 a0 (Set.Ici 0)

/-- Extended nonnegative integration makes an infinite blueshift fail the finite bound. -/
def UniformCompleteBlueshift (ui : ℝ) (F : NullFields) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ v ∈ Set.Ioo ui 0,
    (∫⁻ u in Set.Ioo ui v, ENNReal.ofReal (blueshiftDensity F u v)) ≤ ENNReal.ofReal B

def MuDecay (ui : ℝ) (F : NullFields) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, ui ≤ a ∧ a < 0 ∧
    ∀ u v : ℝ, (u, v) ∈ (originalTriangle ui).points → a < u → mu F u v < ε

def PastTriangleSmallness (vstar : ℝ) (F : NullFields) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ a < vstar ∧
    ∀ U V : ℝ, a < U → U < V → V < vstar → mu F U V < ε

/-- Explicit BV Theorem 5.1 input: the returned larger development is closed. -/
def BVContinuation51 : Prop :=
  ∀ (vstar : ℝ) (a0 : ℝ → ℝ) (F0 : NullFields),
    0 < vstar → C1DatumOnHalfLine a0 →
    HasInitialAlpha (puncturedTriangle 0 vstar) F0 a0 →
    (∀ w : ℝ, 0 < w → w < vstar → C1OnClosedSubtriangle F0 w) →
    PastTriangleSmallness vstar F0 →
    ∃ w1 : ℝ, vstar < w1 ∧ ∃ G : NullFields,
      NormalizedC1Solution 0 (closedTriangle 0 w1) G ∧
      HasInitialAlpha (closedTriangle 0 w1) G a0

/-- Explicit BV Theorem 3.1 input in the normalized chart: admissible closed developments
based at zero with the same C¹ alpha datum agree on their actual intersection.
No reconstruction of seven-field initial traces is a prerequisite. -/
def BVUniqueness31 : Prop :=
  ∀ (D E : TriangleDomain) (G H : NullFields) (a0 : ℝ → ℝ),
    AdmissibleDevelopmentDomain 0 D → AdmissibleDevelopmentDomain 0 E →
    C1DatumOnHalfLine a0 →
    NormalizedC1Solution 0 D G → NormalizedC1Solution 0 E H →
    HasInitialAlpha D G a0 → HasInitialAlpha E H a0 →
    FieldsAgreeOnIntersection D E G H

/-- Exact final smaller closed triangle; its endpoint δ is beyond zero.
Obtaining it strictly inside the BV development is an internal restriction step. -/
def Continuation (ui : ℝ) (F : NullFields) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ G : NullFields,
    NormalizedC1Solution ui (closedTriangle ui δ) G ∧
    FieldsAgreeOnIntersection (originalTriangle ui) (closedTriangle ui δ) F G

/-- Unproved target proposition: only source standing assumptions and explicit laws. -/
def uniformly_bounded_blueshift_implies_mu_decay (ui : ℝ) (F : NullFields) : Prop :=
  ∀ (_hui : ui < 0)
    (_hRegularity : LocalC1Fields (originalTriangle ui) F)
    (_hCentre : RegularCentre (originalTriangle ui) F)
    (_hGauge : InitialGauge ui (originalTriangle ui) F)
    (_hSigns : UntrappedSigns (originalTriangle ui) F)
    (_hDatum : C1InitialAlphaOnNeighborhood ui F)
    (_hRu : RadiusULaw (originalTriangle ui) F)
    (_hRv : RadiusVLaw (originalTriangle ui) F)
    (_hPhiU : ScalarULaw (originalTriangle ui) F)
    (_hPhiV : ScalarVLaw (originalTriangle ui) F)
    (_hLambdaU : LambdaULaw (originalTriangle ui) F)
    (_hNuV : NuVLaw (originalTriangle ui) F)
    (_hMassU : MassULaw (originalTriangle ui) F)
    (_hMassV : MassVLaw (originalTriangle ui) F)
    (_hThetaU : ThetaULaw (originalTriangle ui) F)
    (_hZetaV : ZetaVLaw (originalTriangle ui) F)
    (_hBV410a : AlphaRatioULaw (originalTriangle ui) F)
    (_hBV52 : WeightedAlphaDerivativeULaw (originalTriangle ui) F)
    (_hBlueshift : UniformCompleteBlueshift ui F), MuDecay ui F

/-- Unproved joint target, with BV existence and uniqueness as explicit inputs.
It neither assumes the decay proposition nor adds any internally proved estimate. -/
def uniformly_bounded_blueshift_and_continuation (ui : ℝ) (F : NullFields) : Prop :=
  ∀ (_hui : ui < 0)
    (_hRegularity : LocalC1Fields (originalTriangle ui) F)
    (_hCentre : RegularCentre (originalTriangle ui) F)
    (_hGauge : InitialGauge ui (originalTriangle ui) F)
    (_hSigns : UntrappedSigns (originalTriangle ui) F)
    (_hDatum : C1InitialAlphaOnNeighborhood ui F)
    (_hRu : RadiusULaw (originalTriangle ui) F)
    (_hRv : RadiusVLaw (originalTriangle ui) F)
    (_hPhiU : ScalarULaw (originalTriangle ui) F)
    (_hPhiV : ScalarVLaw (originalTriangle ui) F)
    (_hLambdaU : LambdaULaw (originalTriangle ui) F)
    (_hNuV : NuVLaw (originalTriangle ui) F)
    (_hMassU : MassULaw (originalTriangle ui) F)
    (_hMassV : MassVLaw (originalTriangle ui) F)
    (_hThetaU : ThetaULaw (originalTriangle ui) F)
    (_hZetaV : ZetaVLaw (originalTriangle ui) F)
    (_hBV410a : AlphaRatioULaw (originalTriangle ui) F)
    (_hBV52 : WeightedAlphaDerivativeULaw (originalTriangle ui) F)
    (_hBV51 : BVContinuation51)
    (_hBV31 : BVUniqueness31)
    (_hBlueshift : UniformCompleteBlueshift ui F), MuDecay ui F ∧ Continuation ui F

end ExtensionPrinciple
