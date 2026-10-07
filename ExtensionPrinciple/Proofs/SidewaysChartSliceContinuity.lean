import ExtensionPrinciple.Proofs.SidewaysStoppedChart
import ExtensionPrinciple.Proofs.CylinderChartScalarTransport

/-! Direct original-field continuity on the final stopped chart slice.
Source TeX831–844,895,1137–1148. This is a regularity consequence, not an
extra estimate or hypothesis. The coordinate inverses occur in the inner map. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_stopped_chart_alphaRatio_continuousOn
    {ui U : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) :
    ContinuousOn (fun t : ℝ => alphaRatio F
      (radiusCylinderOutgoingTimeInverse F C (radiusCylinderBoundaryTime F C U))
      (radiusCylinderIncomingTimeInverse F C t))
      (Set.Icc 0 (radiusCylinderBoundaryTime F C U)) := by
  let T := radiusCylinderBoundaryTime F C U
  let J := Set.Icc 0 T
  have hStop := source_radiusCylinder_stopped_time_triangle hSource hC hEnd hEndOff
  have hCarrier : ∀ t ∈ J, (T,t) ∈ sidewaysTimeTriangle T :=
    fun t ht => ⟨ht.1,ht.2,le_rfl⟩
  have hIn : ContinuousOn (radiusCylinderIncomingTimeInverse F C) J :=
    (radiusCylinder_coordinate_inverse_calculus hSource hC).2.2.continuousOn.mono
      (fun t ht => (hStop.2 (T,t) (hCarrier t ht)).2.1.2.1)
  have hPair : ContinuousOn
      (fun t : ℝ => (radiusCylinderOutgoingTimeInverse F C T,
        radiusCylinderIncomingTimeInverse F C t)) J :=
    continuousOn_const.prodMk hIn
  have hPoint : ∀ t ∈ J,
      (radiusCylinderOutgoingTimeInverse F C T,radiusCylinderIncomingTimeInverse F C t)
        ∈ (originalTriangle ui).points :=
    fun t ht => (hStop.2 (T,t) (hCarrier t ht)).2.2.1.1
  have hOriginal := (source_ratios_C1On hSource).2.continuousOn
  have hSlice := hOriginal.comp hPair hPoint
  exact hSlice

end ExtensionPrinciple.Proofs
