import ExtensionPrinciple.Internal.Geometry

/-! P05 statement only. Source TeX 508–710; dependencies S,E410,P03,P04.
The strip bootstrap P04 is internal proof work, not another binder. -/
noncomputable section
namespace ExtensionPrinciple.Internal

/-- Uniform scalar output with one constant for the whole original domain. -/
def ScalarConclusion (ui : ℝ) (F : NullFields) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p ∈ (originalTriangle ui).points,
    |scalarRatio F p.1 p.2| + |alphaRatio F p.1 p.2| + |F.phi p.1 p.2| ≤ C

/-- P05 with the explicit BV (4.10a) input and the produced P03 output.
Constants depend on fixed data/B, not the incoming ray, running maximum or point. -/
def uniformScalarBounds (ui : ℝ) (F : NullFields) : Prop :=
  ∀ (_hSource : OriginalData ui F) (B : ℝ) (_hB : 0 ≤ B)
    (_hBlueshift : CompleteBlueshiftBound ui F B)
    (_hBV410a : AlphaRatioULaw (originalTriangle ui) F)
    (_hP03 : GeometryConclusion ui F B), ScalarConclusion ui F

end ExtensionPrinciple.Internal
