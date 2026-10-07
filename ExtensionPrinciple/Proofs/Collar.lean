import ExtensionPrinciple.Proofs.CollarSharpArrival
import ExtensionPrinciple.Proofs.CollarDeficitBound

/-! Integrated P09 collar transport and annular deficit, latest TeX
949–1028. The arrival point and every earlier stopped-ray premise are
produced internally. No BV continuation/uniqueness input is used. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The concrete kernel-integral convention is exactly the paper's H. -/
theorem collarCoefficientKernel_integral_eq {M b L : ℝ} :
    (∫ x in b..L, collarCoefficientKernel M L x) =
      2*(∫ x in b..L, (x⁻¹-L⁻¹)/(1-2*M/x)^2) := by
  simp only [collarCoefficientKernel,mul_div_assoc,intervalIntegral.integral_const_mul]

/-- The source collar lemma: actual arrival within the sharp duration and
both deficit bounds at every time before that same arrival. -/
theorem source_radiusCylinder_collar_transport_and_deficit
    {ui b : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGap : 2*radiusCylinderIncomingMassCap F C < b)
    (hbL : b < C.radius)
    (hBudget : (C.radius-b)+2*radiusCylinderIncomingMassCap F C*
      Real.log ((C.radius-2*radiusCylinderIncomingMassCap F C)/
        (b-2*radiusCylinderIncomingMassCap F C)) ≤
          Internal.boundaryDuration F C C.a0 C.a1) :
    ∃ u ∈ Set.Icc C.a0 C.a1,
      (u,C.boundary C.a0) ∈ (originalTriangle ui).offAxis ∧
      (u,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C ∧
      F.r u (C.boundary C.a0)=b ∧
      Internal.boundaryDuration F C C.a0 u ≤
        (C.radius-b)+2*radiusCylinderIncomingMassCap F C*
          Real.log ((C.radius-2*radiusCylinderIncomingMassCap F C)/
            (b-2*radiusCylinderIncomingMassCap F C)) ∧
      ∀ s ∈ Set.Icc C.a0 u,
        collarMassDeficit F C s ≤ collarDeficitBudget F C b ∧
          Internal.boundaryTrace C F.m C.a0-collarDeficitBudget F C b-
            radiusCylinderOutgoingFluxTotal F C ≤ F.m s (C.boundary C.a0) := by
  obtain ⟨u,hu,hOff,hPoint,hRadius,hTime⟩ :=
    source_radiusCylinder_collar_sharp_arrival hSource hC hGap hbL hBudget
  have hFacts := source_radiusCylinder_initialRay_segment_geometry hSource hC hPoint
  refine ⟨u,hu,hOff,hPoint,hRadius,hTime,?_⟩
  intro s hs
  have hb : b ≤ F.r s (C.boundary C.a0) := by
    rw [← hRadius]
    exact (hFacts s hs).2.2.1
  exact source_radiusCylinder_collar_deficit_bounds hSource hC (hFacts s hs).2.1 hGap hb

end ExtensionPrinciple.Proofs
