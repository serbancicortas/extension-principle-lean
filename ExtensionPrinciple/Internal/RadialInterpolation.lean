import ExtensionPrinciple.Internal.ScalarBounds

/-! P06 statement only. Source TeX 711–786; dependencies S,E52,P01,P02,P03,P05.
Duhamel and cubic interpolation remain internal; BV (5.2) is not proved. -/
noncomputable section
namespace ExtensionPrinciple.Internal

/-- Shared constant for the two conclusions of the source radial derivative lemma. -/
def RadialInterpolationConclusion (ui : ℝ) (F : NullFields) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p ∈ (originalTriangle ui).points,
    |weightedAlphaDerivative (originalTriangle ui) F p.1 p.2| ≤ C ∧
    |scalarRatio F p.1 p.2| ^ 3 ≤ C * mu F p.1 p.2

/-- P06: explicit differentiated BV law and produced geometric/scalar outputs.
E410 was consumed by P05; no extra E410 premise is needed once its output is given. -/
def radialDerivativeAndInterpolation (ui : ℝ) (F : NullFields) : Prop :=
  ∀ (_hSource : OriginalData ui F) (B : ℝ) (_hB : 0 ≤ B)
    (_hBlueshift : CompleteBlueshiftBound ui F B)
    (_hBV52 : WeightedAlphaDerivativeULaw (originalTriangle ui) F)
    (_hP03 : GeometryConclusion ui F B) (_hP05 : ScalarConclusion ui F),
    RadialInterpolationConclusion ui F

end ExtensionPrinciple.Internal
