import ExtensionPrinciple.Proofs.SmallMassVolterraRegion
import ExtensionPrinciple.Proofs.CylinderCoordinateInverseMonotonicity

/-! Every integration point stays in the same actual entered region,
latest TeX1264–1277. Radius order is derived from the source signs and
coordinate order, rather than assumed as an operator premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem smallMassVolterraRegion_integration_points
    {ui K b0 s t σ z : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hK : 1 ≤ K) (hp : (s,t) ∈ smallMassVolterraRegion ui F C K b0)
    (hσ : σ ∈ Set.Icc t s) (hz : z ∈ Set.Icc t σ) :
    (σ,z) ∈ smallMassVolterraRegion ui F C K b0 ∧
    radiusCylinderChartRadius F C s t ≤ radiusCylinderChartRadius F C σ t ∧
    radiusCylinderChartRadius F C σ t ≤ radiusCylinderChartRadius F C σ z := by
  have hChart := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hp.1
  have ht0 : 0 ≤ t := (mul_nonneg (zero_le_one.trans hK) hC.2.1.le).trans hp.2.1
  have htS := hChart.2.2.trans hChart.1.2
  have hσS : σ ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) :=
    ⟨ht0.trans hσ.1,hσ.2.trans hChart.1.2⟩
  have hGamma := (radiusCylinder_chartAxis_strictMonoOn hSource hC).monotoneOn
    hσS hChart.1 hσ.2
  have hσt : (σ,t) ∈ radiusCylinderChartPoints (originalTriangle ui) F C :=
    (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC σ t).mpr
      ⟨hσS,hGamma.trans hChart.2.1,hσ.1⟩
  have hσz : (σ,z) ∈ radiusCylinderChartPoints (originalTriangle ui) F C :=
    (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC σ z).mpr
      ⟨hσS,(hGamma.trans hChart.2.1).trans hz.1,hz.2⟩
  have hInverse := radiusCylinder_coordinate_inverse_strictMonoOn hSource hC
  have hUorder := hInverse.1.monotoneOn hσS hChart.1 hσ.2
  have hProps := radiusCylinder_coordinate_inverse_properties hSource hC
  have hT : t ∈ Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
      (radiusCylinderBoundaryTime F C C.a1) := ⟨hProps.1.2.2.le.trans ht0,htS⟩
  have hZ : z ∈ Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
      (radiusCylinderBoundaryTime F C C.a1) :=
    ⟨hT.1.trans hz.1,hz.2.trans hσS.2⟩
  have hVorder := hInverse.2.monotoneOn hT hZ hz.1
  have hBijection := radiusCylinder_chart_bijection hSource hC
  have hOld := (hBijection.2 (s,t) hp.1).1
  have hOldσt := (hBijection.2 (σ,t) hσt).1
  have hOldσz := (hBijection.2 (σ,z) hσz).1
  have hOldCoords := (originalTriangle_mem_iff ui _).mp hOld.1
  have hσtCoords := (originalTriangle_mem_iff ui _).mp hOldσt.1
  have hσzCoords := (originalTriangle_mem_iff ui _).mp hOldσz.1
  have hAnti := source_radius_incoming_strictAntiOn_domain hSource
    hσtCoords.1 hUorder hOldCoords.2.1 hOldCoords.2.2.2 hOldCoords.2.2.1
  have hIncoming : radiusCylinderChartRadius F C s t ≤ radiusCylinderChartRadius F C σ t :=
    hAnti.antitoneOn ⟨le_rfl,hUorder⟩ ⟨hUorder,le_rfl⟩ hUorder
  have hMono := source_radius_outgoing_strictMonoOn_domain hSource hσtCoords.1 hσtCoords.2.2.1
  have hOutgoing : radiusCylinderChartRadius F C σ t ≤ radiusCylinderChartRadius F C σ z :=
    hMono.monotoneOn ⟨hσtCoords.2.1,hσtCoords.2.2.2⟩
      ⟨hσzCoords.2.1,hσzCoords.2.2.2⟩ hVorder
  exact ⟨⟨hσz,hp.2.1.trans hz.1,hp.2.2.trans (hIncoming.trans hOutgoing)⟩,
    hIncoming,hOutgoing⟩

end ExtensionPrinciple.Proofs
