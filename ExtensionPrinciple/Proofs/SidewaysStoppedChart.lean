import ExtensionPrinciple.Proofs.SidewaysSourceRegion
import ExtensionPrinciple.Proofs.SidewaysTimeTriangle
import ExtensionPrinciple.Proofs.CylinderChartBijection
import ExtensionPrinciple.Proofs.CylinderChartNormalization

/-! Actual compact time-triangle carrier for the sideways comparison,
latest TeX824–850,1119–1129. The incoming initial ray is stopped before
the regular axis; inverse labels and all integration points are certified. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The full closed time triangle through an actual off-axis initial-ray
endpoint maps into the stopped source region, with its actual radius bounds. -/
theorem source_radiusCylinder_stopped_time_triangle
    {ui U : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) :
    0 ≤ radiusCylinderBoundaryTime F C U ∧
      ∀ q ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U),
        radiusCylinderChartInverse F C q ∈ radiusCylinderSidewaysRegion C U ∧
          q ∈ radiusCylinderChartPoints (originalTriangle ui) F C ∧
          radiusCylinderChartInverse F C q ∈ (originalTriangle ui).offAxis ∧
          F.r U (C.boundary C.a0) ≤ radiusCylinderChartRadius F C q.1 q.2 ∧
          radiusCylinderChartRadius F C q.1 q.2 ≤ C.radius := by
  have hU := hEnd.2.1
  have hProps := radiusCylinder_coordinate_inverse_properties hSource hC
  have hNorm := radiusCylinder_chart_boundary_normalization hSource hC
  have hTime := radiusCylinder_boundaryTime_calculus hSource hC
  have hLabelMono := (radiusCylinder_boundary_label_inverse hSource hC).1.monotoneOn
  let J := Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)
  have hTU : 0 ≤ radiusCylinderBoundaryTime F C U := by
    simpa only [hNorm.1] using hTime.2.2.monotoneOn ⟨le_rfl,hC.1.le⟩ hU hU.1
  have hTop : radiusCylinderBoundaryTime F C U ≤ radiusCylinderBoundaryTime F C C.a1 :=
    hTime.2.2.monotoneOn hU ⟨hC.1.le,le_rfl⟩ hU.2
  have hUI : radiusCylinderBoundaryTime F C U ∈ J := ⟨hTU,hTop⟩
  have hOutOrder : ∀ x ∈ J, ∀ y ∈ J, x ≤ y →
      radiusCylinderOutgoingTimeInverse F C x ≤ radiusCylinderOutgoingTimeInverse F C y := by
    intro x hx y hy hxy
    by_contra hn
    have hlt := hTime.2.2 (hProps.2.1.2.1 y hy) (hProps.2.1.2.1 x hx) (lt_of_not_ge hn)
    rw [hProps.2.1.2.2.2 y hy,hProps.2.1.2.2.2 x hx] at hlt
    exact (not_lt_of_ge hxy) hlt
  have hOutUpper : ∀ s ∈ J, s ≤ radiusCylinderBoundaryTime F C U →
      radiusCylinderOutgoingTimeInverse F C s ≤ U := by
    intro s hs hsu
    simpa only [hProps.2.1.2.2.1 U hU] using hOutOrder s hs _ hUI hsu
  have hInBoundary : ∀ t ∈ J,
      radiusCylinderIncomingTimeInverse F C t =
        C.boundary (radiusCylinderOutgoingTimeInverse F C t) := by
    intro t ht
    have hu := hProps.2.1.2.1 t ht
    have hStart := hC.2.2 C.a0 ⟨le_rfl,hC.1.le⟩
    have hStartOrder : C.a0 < C.boundary C.a0 := hStart.1.2
    have hBoundaryRange : C.boundary (radiusCylinderOutgoingTimeInverse F C t) ∈
        Set.Icc C.a0 (C.boundary C.a1) :=
      ⟨hStartOrder.le.trans (hLabelMono ⟨le_rfl,hC.1.le⟩ hu hu.1),
        hLabelMono hu ⟨hC.1.le,le_rfl⟩ hu.2⟩
    have hBoundaryTime := (hNorm.2.2 _ hu).1.trans (hProps.2.1.2.2.2 t ht)
    have hLeft := hProps.2.2.2.2.1 _ hBoundaryRange
    rw [hBoundaryTime] at hLeft
    exact hLeft
  refine ⟨hTU,?_⟩
  intro q hq
  rcases hq with ⟨ht0,hts,hsT⟩
  have hs : q.1 ∈ J := ⟨ht0.trans hts,hsT.trans hTop⟩
  have ht : q.2 ∈ J := ⟨ht0,(hts.trans hsT).trans hTop⟩
  have hus := hProps.2.1.2.1 q.1 hs
  have hut := hProps.2.1.2.1 q.2 ht
  have hRegion : radiusCylinderChartInverse F C q ∈ radiusCylinderSidewaysRegion C U := by
    change radiusCylinderOutgoingTimeInverse F C q.1 ∈ Set.Icc C.a0 U ∧
      C.boundary C.a0 ≤ radiusCylinderIncomingTimeInverse F C q.2 ∧
      radiusCylinderIncomingTimeInverse F C q.2 ≤
        C.boundary (radiusCylinderOutgoingTimeInverse F C q.1)
    rw [hInBoundary q.2 ht]
    exact ⟨⟨hus.1,hOutUpper q.1 hs hsT⟩,
      hLabelMono ⟨le_rfl,hC.1.le⟩ hut hut.1,
      hLabelMono hut hus (hOutOrder q.2 ht q.1 hs hts)⟩
  have hGeometry := source_radiusCylinder_sideways_region_geometry hSource hC hEnd hEndOff
    (radiusCylinderChartInverse F C q) hRegion
  have hChart : q ∈ radiusCylinderChartPoints (originalTriangle ui) F C :=
    ⟨hs,⟨hProps.1.2.2.le.trans ht0,ht.2⟩,hGeometry.2.1⟩
  exact ⟨hRegion,hChart,hGeometry.1,hGeometry.2.2.1,hGeometry.2.2.2⟩

end ExtensionPrinciple.Proofs
