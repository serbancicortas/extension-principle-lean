import ExtensionPrinciple.Proofs.CylinderChartDomain
import ExtensionPrinciple.Proofs.CylinderChartScalarTransport

/-! Scalar radial ratios in the fixed characteristic chart, source TeX840–844.
Chosen within-derivatives are identified only on nondegenerate actual incoming
slices, and scalar derivatives are used only at actual off-axis source points. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The actual chart derivatives preserve theta/lambda and alpha/lambda;
no rescaled scalar ratio or singleton derivative is presumed. -/
theorem radiusCylinder_chart_radial_ratios {D : TriangleDomain} {F : NullFields}
    {C : Internal.RadiusCylinder} (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) {s t : ℝ}
    (hq : (s,t) ∈ radiusCylinderChartPoints D F C)
    (hp : (radiusCylinderOutgoingTimeInverse F C s,
      radiusCylinderIncomingTimeInverse F C t) ∈ D.offAxis) :
    radiusCylinderChartRadius F C s t *
      derivWithin (fun y => radiusCylinderChartScalar F C s y)
        (radiusCylinderChartTSlice D F C s) t /
      derivWithin (fun y => radiusCylinderChartRadius F C s y)
        (radiusCylinderChartTSlice D F C s) t =
      scalarRatio F (radiusCylinderOutgoingTimeInverse F C s)
        (radiusCylinderIncomingTimeInverse F C t) ∧
    derivWithin (fun y => radiusCylinderChartRadius F C s y *
      radiusCylinderChartScalar F C s y) (radiusCylinderChartTSlice D F C s) t /
      derivWithin (fun y => radiusCylinderChartRadius F C s y)
        (radiusCylinderChartTSlice D F C s) t =
      alphaRatio F (radiusCylinderOutgoingTimeInverse F C s)
        (radiusCylinderIncomingTimeInverse F C t) := by
  have hs := hq.1
  have hSlice := radiusCylinder_chartAxis_timeSlice hSource hC s hs
  have hqt := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hq
  have hUD : UniqueDiffWithinAt ℝ (radiusCylinderChartTSlice D F C s) t := by
    rw [hSlice.2]
    exact (uniqueDiffOn_Icc hSlice.1).uniqueDiffWithinAt ⟨hqt.2.1,hqt.2.2⟩
  have hR := (radiusCylinder_chartRadius_partialDerivatives hSource hC s t hq).2
  have hPhi := (radiusCylinder_chartScalar_partialDerivatives hSource hC s t hq hp).2.1
  have hRChosen := hR.derivWithin hUD
  have hPhiChosen := hPhi.derivWithin hUD
  have hProductChosen := (hR.mul hPhi).derivWithin hUD
  change derivWithin (fun y => radiusCylinderChartRadius F C s y *
    radiusCylinderChartScalar F C s y) (radiusCylinderChartTSlice D F C s) t = _ at hProductChosen
  have hLambdaNe := (hSource.2.2.1 _ hp.1).1.ne'
  have hRadiusNe := (hSource.2.1.2.2.2.2 _ hp).ne'
  have hv := (radiusCylinder_coordinate_inverse_properties hSource hC).2.2.2.1 t hq.2.1
  have hGNe := ((radiusCylinder_incomingTime_extension_properties hSource hC).2.1
    (radiusCylinderIncomingTimeInverse F C t) hv.2).2.ne'
  constructor
  · rw [hRChosen,hPhiChosen]
    dsimp [radiusCylinderChartRadius,scalarRatio]
    field_simp [hLambdaNe,hRadiusNe,hGNe]
  · rw [hRChosen,hProductChosen]
    dsimp [radiusCylinderChartRadius,radiusCylinderChartScalar,alphaRatio,alpha]
    field_simp [hLambdaNe,hRadiusNe,hGNe]

end ExtensionPrinciple.Proofs
