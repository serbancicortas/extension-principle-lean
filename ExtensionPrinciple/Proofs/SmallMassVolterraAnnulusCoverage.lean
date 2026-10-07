import ExtensionPrinciple.Proofs.CylinderRadialCoordinateCalculus
import ExtensionPrinciple.Proofs.SmallMassWeakRadiusGrowth
import ExtensionPrinciple.Proofs.CylinderChartOuterBoundary

/-! The entry-ray coverage argument, latest TeX1375–1378. The late annulus
is proved to lie in the entered Volterra region; this is not a root premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_small_observation_annulus_coverage
    {ui κ K δ s t : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    (hp : (s,t) ∈ radiusCylinderChartPoints (originalTriangle ui) F C)
    (hLate : (K+2)*C.radius ≤ s)
    (hCollar : 32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤
      radiusCylinderChartRadius F C s t) :
    (s,t) ∈ smallMassVolterraRegion ui F C K
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)) := by
  have hChart := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
    hSource hC s t).mp hp
  have hRow := radiusCylinder_chart_radial_coordinate_calculus hSource hC hChart.1
  have hKLate : K*C.radius ≤ s := by nlinarith only [hLate,hC.2.1.le]
  have hEntered : K*C.radius ≤ t := by
    by_contra hn
    have htK : t < K*C.radius := lt_of_not_ge hn
    have hPointK : (s,K*C.radius) ∈ radiusCylinderChartPoints (originalTriangle ui) F C :=
      (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s _).mpr
        ⟨hChart.1,hChart.2.1.trans htK.le,hKLate⟩
    have hRadiusOrder := hRow.2.2.2.2.1.monotoneOn
      ⟨hChart.2.1,hChart.2.2⟩ ⟨hChart.2.1.trans htK.le,hKLate⟩ htK.le
    have hRegionK : (s,K*C.radius) ∈ smallMassVolterraRegion ui F C K
        (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)) :=
      ⟨hPointK,le_rfl,hCollar.trans hRadiusOrder⟩
    have hGrowth := source_radiusCylinder_small_observation_weak_radius_growth
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hRegionK
      (σ := K*C.radius) ⟨le_rfl,hKLate⟩
    have hKLRange : K*C.radius ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) :=
      ⟨mul_nonneg (zero_le_one.trans hK) hC.2.1.le,hKLate.trans hChart.1.2⟩
    have hBoundary := (radiusCylinder_chart_outer_boundary hSource hC _ hKLRange).2.1
    rw [hBoundary] at hGrowth
    have hM : 0 < (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0 :=
      mul_pos (by positivity) hMass
    have hLower := hCollar.trans hRadiusOrder
    nlinarith only [hGrowth,hLate,hM,hLower]
  exact ⟨hp,hEntered,hCollar⟩

end ExtensionPrinciple.Proofs
