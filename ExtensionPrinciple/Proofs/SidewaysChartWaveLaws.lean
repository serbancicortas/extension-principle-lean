import ExtensionPrinciple.Proofs.SidewaysChartFirstDerivatives
import ExtensionPrinciple.Proofs.SidewaysIncomingWave

/-! Source-derived mixed wave laws in the actual normalized chart,
latest TeX908–910,1110–1119. Only certified off-axis slices are used. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Both mixed chart laws follow from the original-coordinate wave laws
and the proven inverse-coordinate derivatives; no C² premise is used. -/
theorem radiusCylinder_chartShiftedScalar_mixedDerivatives
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C) (c s t : ℝ)
    (hq : (s,t) ∈ radiusCylinderChartPoints (originalTriangle ui) F C)
    (hOff : radiusCylinderChartInverse F C (s,t) ∈ (originalTriangle ui).offAxis) :
    HasDerivWithinAt (fun y => radiusCylinderChartShiftedScalarS F C c s y)
        (-radiusCylinderChartWavePotential F C s t * radiusCylinderChartShiftedScalar F C c s t)
        (radiusCylinderChartTSlice (originalTriangle ui) F C s) t ∧
      HasDerivWithinAt (fun x => radiusCylinderChartShiftedScalarT F C c x t)
        (-radiusCylinderChartWavePotential F C s t * radiusCylinderChartShiftedScalar F C c s t)
        (radiusCylinderChartUSlice (originalTriangle ui) F C t) s := by
  have hCalc := radiusCylinder_coordinate_inverse_calculus hSource hC
  let u := radiusCylinderOutgoingTimeInverse F C s
  let v := radiusCylinderIncomingTimeInverse F C t
  have hUSub : radiusCylinderChartUSlice (originalTriangle ui) F C t ⊆
      Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := fun _ hx => hx.1
  have hTSub : radiusCylinderChartTSlice (originalTriangle ui) F C s ⊆
      Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
        (radiusCylinderBoundaryTime F C C.a1) := fun _ hx => hx.2.1
  have hUMap : Set.MapsTo (radiusCylinderOutgoingTimeInverse F C)
      (radiusCylinderChartUSlice (originalTriangle ui) F C t)
      ((originalTriangle ui).uSlice v) := fun _ hx => hx.2.2.1
  have hTMap : Set.MapsTo (radiusCylinderIncomingTimeInverse F C)
      (radiusCylinderChartTSlice (originalTriangle ui) F C s)
      ((originalTriangle ui).vSlice u) := fun _ hx => hx.2.2.1
  have hOriginalS := (shiftedScalarIncomingDerivative_vLaw_eq_neg_sidewaysWavePotential0
    hSource c hOff).div_const (-F.nu u (C.boundary u))
  have hOriginalT := (shiftedScalarOutgoingDerivative_eq_neg_sidewaysWavePotential0
    hSource c hOff).div_const (radiusCylinderEntryDensityExtension F C v)
  have hMixedS := hOriginalS.comp t ((hCalc.2.1 t hq.2.1).mono hTSub) hTMap
  have hMixedT := hOriginalT.comp s ((hCalc.1.1 s hq.1).mono hUSub) hUMap
  constructor
  · change HasDerivWithinAt
      ((fun y => (F.nu u y*(F.phi u y-c)+F.zeta u y)/(-F.nu u (C.boundary u))) ∘
        radiusCylinderIncomingTimeInverse F C) _ _ t
    apply hMixedS.congr_deriv
    dsimp [radiusCylinderChartWavePotential,radiusCylinderChartShiftedScalar,radiusCylinderChartInverse,u,v]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · change HasDerivWithinAt
      ((fun x => (F.lambda x v*(F.phi x v-c)+F.theta x v)/
        radiusCylinderEntryDensityExtension F C v) ∘ radiusCylinderOutgoingTimeInverse F C)
      _ _ s
    apply hMixedT.congr_deriv
    dsimp [radiusCylinderChartWavePotential,radiusCylinderChartShiftedScalar,radiusCylinderChartInverse,u,v]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

end ExtensionPrinciple.Proofs
