import ExtensionPrinciple.Proofs.SidewaysChartMassIntegral

/-! Continuity of the source mass density on the final stopped chart slice.
This is the ordinary restriction of the certified stopped-triangle
continuity, corresponding to latest TeX 1143–1148. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_stopped_chart_massDensity_slice_continuousOn
    {ui U : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) :
    ContinuousOn
      (radiusCylinderChartMassDensity F C (radiusCylinderBoundaryTime F C U))
      (Set.Icc 0 (radiusCylinderBoundaryTime F C U)) := by
  let T := radiusCylinderBoundaryTime F C U
  let J := Set.Icc 0 T
  let H : Point → ℝ := fun p => radiusCylinderChartMassDensity F C p.1 p.2
  let φ : ℝ → Point := fun t => (T,t)
  have hCarrier : Set.MapsTo φ J (sidewaysTimeTriangle T) := by
    intro t ht
    exact ⟨ht.1, ht.2, le_rfl⟩
  have hMap : ContinuousOn φ J :=
    continuousOn_const.prodMk continuousOn_id
  have hDensity : ContinuousOn H (sidewaysTimeTriangle T) := by
    exact source_radiusCylinder_stopped_chartMassDensity_continuousOn hSource hC hEnd hEndOff
  change ContinuousOn (H ∘ φ) J
  exact ContinuousOn.comp hDensity hMap hCarrier

end ExtensionPrinciple.Proofs
