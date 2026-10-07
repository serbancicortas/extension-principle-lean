import ExtensionPrinciple.Proofs.SidewaysNormalizedFields
import ExtensionPrinciple.Proofs.CylinderChartScalarTransport

/-! Actual first derivatives in the normalized sideways chart, latest
TeX 831–844 and 1107–1119. No mixed derivative or integral identity is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Actual normalized incoming first derivative of the shifted scalar. -/
def radiusCylinderChartShiftedScalarS (F : NullFields) (C : Internal.RadiusCylinder)
    (c s t : ℝ) : ℝ :=
  (F.nu (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C t) *
    (F.phi (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C t)-c) +
    F.zeta (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C t)) /
    (-F.nu (radiusCylinderOutgoingTimeInverse F C s)
      (C.boundary (radiusCylinderOutgoingTimeInverse F C s)))

/-- Actual normalized outgoing first derivative of the shifted scalar. -/
def radiusCylinderChartShiftedScalarT (F : NullFields) (C : Internal.RadiusCylinder)
    (c s t : ℝ) : ℝ :=
  (F.lambda (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C t) *
    (F.phi (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C t)-c) +
    F.theta (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C t)) /
    radiusCylinderEntryDensityExtension F C (radiusCylinderIncomingTimeInverse F C t)

/-- Both first within-partials follow from the already proved radius/scalar
chart laws on certified off-axis chart points. -/
theorem radiusCylinder_chartShiftedScalar_partialDerivatives
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C) (c s t : ℝ)
    (hq : (s,t) ∈ radiusCylinderChartPoints (originalTriangle ui) F C)
    (hOff : radiusCylinderChartInverse F C (s,t) ∈ (originalTriangle ui).offAxis) :
    HasDerivWithinAt (fun x => radiusCylinderChartShiftedScalar F C c x t)
        (radiusCylinderChartShiftedScalarS F C c s t)
        (radiusCylinderChartUSlice (originalTriangle ui) F C t) s ∧
      HasDerivWithinAt (fun y => radiusCylinderChartShiftedScalar F C c s y)
        (radiusCylinderChartShiftedScalarT F C c s t)
        (radiusCylinderChartTSlice (originalTriangle ui) F C s) t := by
  have hR := radiusCylinder_chartRadius_partialDerivatives hSource hC s t hq
  have hPhi := radiusCylinder_chartScalar_partialDerivatives hSource hC s t hq hOff
  have hU := hR.1.mul (hPhi.1.sub_const c)
  have hV := hR.2.mul (hPhi.2.1.sub_const c)
  constructor
  · change HasDerivWithinAt
      (fun x => radiusCylinderChartRadius F C x t * (radiusCylinderChartScalar F C x t-c))
      _ _ s
    apply hU.congr_deriv
    rw [hPhi.2.2.1]
    dsimp [radiusCylinderChartShiftedScalarS,radiusCylinderChartScalar]
    ring
  · change HasDerivWithinAt
      (fun y => radiusCylinderChartRadius F C s y * (radiusCylinderChartScalar F C s y-c))
      _ _ t
    apply hV.congr_deriv
    rw [hPhi.2.2.2]
    dsimp [radiusCylinderChartShiftedScalarT,radiusCylinderChartScalar]
    ring

end ExtensionPrinciple.Proofs
