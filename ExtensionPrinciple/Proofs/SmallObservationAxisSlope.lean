import ExtensionPrinciple.Proofs.SmallObservationBoundaryCoefficient

/-! Actual late-axis derivative regularity for the boundary coefficient,
latest TeX1199–1233. Continuity of the chosen slope is recovered from the
C1 chart axis on its nondegenerate complete time interval. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_late_axis_slope_calculus
    {ui κ K : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hK : 1 ≤ K) :
    ContinuousOn (radiusCylinderChartAxisSlope F C)
      (Set.Icc (K*C.radius) (radiusCylinderBoundaryTime F C C.a1)) ∧
    ∀ s ∈ Set.Icc (K*C.radius) (radiusCylinderBoundaryTime F C C.a1),
      HasDerivWithinAt (radiusCylinderChartAxisTime F C) (radiusCylinderChartAxisSlope F C s)
        (Set.Icc (K*C.radius) (radiusCylinderBoundaryTime F C C.a1)) s ∧
      0 < radiusCylinderChartAxisSlope F C s ∧ radiusCylinderChartAxisSlope F C s ≤ K ∧
      0 ≤ radiusCylinderChartAxisTime F C s ∧ radiusCylinderChartAxisTime F C s < s := by
  let S := radiusCylinderBoundaryTime F C C.a1
  let J := Set.Icc (K*C.radius) S
  let γ := radiusCylinderChartAxisTime F C
  let Γ := radiusCylinderChartAxisSlope F C
  have hS : 0 < S := (radiusCylinder_coordinate_inverse_properties hSource hC).1.1
  have hStart : 0 ≤ K*C.radius := mul_nonneg (zero_le_one.trans hK) hC.2.1.le
  have hSubset : J ⊆ Set.Icc 0 S := Set.Icc_subset_Icc hStart le_rfl
  have hRules : ∀ s ∈ J, HasDerivWithinAt γ (Γ s) (Set.Icc 0 S) s ∧ 0 < Γ s ∧ Γ s ≤ K := by
    intro s hs
    simpa only [γ,Γ,radiusCylinderChartAxisSlope] using
      radiusCylinder_late_axis_slope_identity hSource hC hGeometry (hSubset hs) hs.1
  have hC1 : ContDiffOn ℝ 1 γ (Set.Icc 0 S) :=
    (radiusCylinder_chartAxis_properties hSource hC).1
  have hDerivativeContinuous : ContinuousOn (derivWithin γ (Set.Icc 0 S)) (Set.Icc 0 S) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hS)).1 hC1 |>.2
  have hSlopeEq : ∀ s ∈ J, Γ s = derivWithin γ (Set.Icc 0 S) s := by
    intro s hs
    exact ((hRules s hs).1.derivWithin ((uniqueDiffOn_Icc hS) s (hSubset hs))).symm
  refine ⟨(hDerivativeContinuous.mono hSubset).congr hSlopeEq,?_⟩
  intro s hs
  have h := hRules s hs
  exact ⟨h.1.mono hSubset,h.2.1,h.2.2,
    radiusCylinder_late_axis_nonnegative hSource hC hGeometry (hSubset hs) hs.1,
    (radiusCylinder_chartAxis_timeSlice hSource hC s (hSubset hs)).1⟩

end ExtensionPrinciple.Proofs
