import ExtensionPrinciple.Proofs.SmallMassWeakMargin
import ExtensionPrinciple.Proofs.SmallMassOutgoingLapse
import ExtensionPrinciple.Proofs.SmallMassIncomingLapse
import ExtensionPrinciple.Proofs.CylinderLateIncomingBounds

/-! The joint actual-chart weak collar, latest TeX1241–1258. Both lapse
comparisons are proved on their actual source rays, including the incoming
entry certificate. No rate bounds are taken as source premises. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_small_observation_weak_chart_rates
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
    (hq : (s,t) ∈ radiusCylinderChartPoints (originalTriangle ui) F C)
    (hLate : K*C.radius ≤ s)
    (hCollar : 32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤
      radiusCylinderChartRadius F C s t) :
    let u := radiusCylinderOutgoingTimeInverse F C s
    let v := radiusCylinderIncomingTimeInverse F C t
    (1:ℝ)/2 ≤ 1-mu F u v ∧ 1-mu F u v ≤ 1 ∧
    (1:ℝ)/2 ≤ -radiusCylinderOutgoingRate F C u v ∧
      -radiusCylinderOutgoingRate F C u v ≤ 1 ∧
    (1:ℝ)/2 ≤ radiusCylinderIncomingRate F C u v ∧
      radiusCylinderIncomingRate F C u v ≤ 1 := by
  let u := radiusCylinderOutgoingTimeInverse F C s
  let v := radiusCylinderIncomingTimeInverse F C t
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  change 32*M ≤ F.r u v at hCollar
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hRpos : 0 < F.r u v := (mul_pos (by norm_num : (0:ℝ)<32) hM).trans_le hCollar
  have hGap : 2*M < F.r u v := by nlinarith only [hCollar,hM]
  have hModelMargin : (1:ℝ)/2 ≤ 1-2*M/F.r u v := by
    have hRatio : 2*M/F.r u v ≤ (1:ℝ)/2 := by
      apply (div_le_iff₀ hRpos).2
      nlinarith only [hCollar,hM.le]
    linarith only [hRatio]
  have hOld : (u,v) ∈ Internal.cylinderPoints (originalTriangle ui) F C := by
    simpa only [u,v,radiusCylinderChartInverse] using
      ((radiusCylinder_chart_bijection hSource hC).2 (s,t) hq).1
  have hMargin := source_radiusCylinder_small_observation_weak_margin
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hOld hCollar
  have hOutgoing := source_radiusCylinder_small_observation_normalizedLapse_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hOld hGap
  have hOutgoingLower : (1:ℝ)/2 ≤ -radiusCylinderOutgoingRate F C u v := by
    simpa only [radiusCylinderOutgoingRate,neg_div] using hModelMargin.trans hOutgoing.1
  have hOutgoingUpper : -radiusCylinderOutgoingRate F C u v ≤ 1 := by
    simpa only [radiusCylinderOutgoingRate,neg_div] using hOutgoing.2
  have hChart := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hq
  have htNonneg : 0 ≤ t :=
    (radiusCylinder_late_axis_nonnegative hSource hC hGeometry hChart.1 hLate).trans hChart.2.1
  have hCoordinates := radiusCylinder_coordinate_inverse_properties hSource hC
  have hTUpper := hChart.2.2.trans hChart.1.2
  have hIncomingRange : t ∈ Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
      (radiusCylinderBoundaryTime F C C.a1) :=
    ⟨hCoordinates.1.2.2.le.trans htNonneg,hTUpper⟩
  have hvRange := hCoordinates.2.2.2.1 t hIncomingRange
  have hEntered : C.boundary C.a0 ≤ v := by
    by_contra hn
    have hNeg := (radiusCylinder_incomingTimeExtension_strictMono hSource hC).2 v (lt_of_not_ge hn)
    have hInverse := hCoordinates.2.2.2.2.2 t hIncomingRange
    rw [hInverse] at hNeg
    exact (not_lt_of_ge htNonneg) hNeg
  let a := radiusCylinderBoundaryInverse C v
  have hBoundary := radiusCylinder_boundary_label_inverse hSource hC
  have ha : a ∈ Set.Icc C.a0 C.a1 := hBoundary.2.2.1 v ⟨hEntered,hvRange.2⟩
  have hEntry : C.boundary a = v := hBoundary.2.2.2.2 v ⟨hEntered,hvRange.2⟩
  have hLabels := radiusCylinder_point_label_bounds hSource hC hOld
  have hau : a ≤ u := by
    by_contra hn
    have h := hBoundary.1 hOld.2.1 ha (lt_of_not_ge hn)
    rw [hEntry] at h
    exact (not_lt_of_ge hLabels.2.1) h
  have huv : u < v := by
    have hCoords := (originalTriangle_mem_iff ui (u,v)).mp hOld.1
    by_contra hn
    have heq : u = v := le_antisymm hCoords.2.1 (le_of_not_gt hn)
    have hAxis := (hSource.2.1.2.2.2.1 u (by simpa only [← heq] using hOld.1)).1
    rw [← heq,hAxis] at hRpos
    exact (lt_irrefl 0) hRpos
  have hIncoming := source_radiusCylinder_small_observation_incomingLapse_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation ha ⟨hau,hOld.2.1.2⟩
      (by simpa only [hEntry] using huv) (by simpa only [hEntry] using hGap)
  have hDensity := (radiusCylinder_chart_boundary_normalization hSource hC).2.2 a ha |>.2.1
  rw [hEntry] at hDensity hIncoming
  have hIncomingLower : (1:ℝ)/2 ≤ radiusCylinderIncomingRate F C u v := by
    simpa only [radiusCylinderIncomingRate,hDensity] using hModelMargin.trans hIncoming.1
  have hIncomingUpper : radiusCylinderIncomingRate F C u v ≤ 1 := by
    simpa only [radiusCylinderIncomingRate,hDensity] using hIncoming.2
  exact ⟨hMargin.1,hMargin.2,hOutgoingLower,hOutgoingUpper,hIncomingLower,hIncomingUpper⟩

end ExtensionPrinciple.Proofs
