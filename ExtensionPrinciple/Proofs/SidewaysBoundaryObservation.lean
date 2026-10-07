import ExtensionPrinciple.Proofs.SidewaysChartBoundary
import ExtensionPrinciple.Proofs.CylinderBoundaryObservationTransport

/-! Actual boundary observation regularity and partial radial-square budget,
latest TeX801–850,1123–1125,1137–1140. No observation estimate is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The literal normalized tangential derivative coefficient. -/
def radiusCylinderChartTangentialBoundary (F : NullFields) (C : Internal.RadiusCylinder)
    (s : ℝ) : ℝ :=
  F.zeta (radiusCylinderOutgoingTimeInverse F C s)
      (C.boundary (radiusCylinderOutgoingTimeInverse F C s)) /
    (-F.nu (radiusCylinderOutgoingTimeInverse F C s)
      (C.boundary (radiusCylinderOutgoingTimeInverse F C s))) +
    scalarRatio F (radiusCylinderOutgoingTimeInverse F C s)
      (C.boundary (radiusCylinderOutgoingTimeInverse F C s))

theorem radiusCylinder_chartObservation_fields_continuousOn
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C) (c : ℝ) :
    ContinuousOn (radiusCylinderChartRadialBoundary F C c)
        (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) ∧
      ContinuousOn (radiusCylinderChartTangentialBoundary F C)
        (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) ∧
      ContinuousOn (radiusCylinderChartObservationDensity F C c)
        (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) := by
  have hInv := (radiusCylinder_coordinate_inverse_calculus hSource hC).1.2.continuousOn
  have hMap := (radiusCylinder_coordinate_inverse_properties hSource hC).2.1.2.1
  have hRatios := source_ratios_C1On hSource
  have hA := ((radiusCylinder_trace_contDiffOn hSource hC hRatios.2).continuousOn).comp hInv hMap
  have hT := ((radiusCylinder_trace_contDiffOn hSource hC hRatios.1).continuousOn).comp hInv hMap
  have hZ := ((radiusCylinder_trace_contDiffOn hSource hC hSource.1.2.2.2.2).continuousOn).comp hInv hMap
  have hN := ((radiusCylinder_trace_contDiffOn hSource hC hSource.1.2.1).continuousOn).neg.comp hInv hMap
  have hNe : ∀ s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1),
      -F.nu (radiusCylinderOutgoingTimeInverse F C s)
        (C.boundary (radiusCylinderOutgoingTimeInverse F C s)) ≠ 0 := by
    intro s hs
    exact neg_ne_zero.mpr
      (hSource.2.2.1 _ (hC.2.2 _ (hMap s hs)).1.1).2.1.ne
  have hR : ContinuousOn (radiusCylinderChartRadialBoundary F C c)
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) := hA.sub continuousOn_const
  have hG : ContinuousOn (radiusCylinderChartTangentialBoundary F C)
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) := (hZ.div hN hNe).add hT
  exact ⟨hR,hG,(hR.pow 2).add (hG.pow 2)⟩

theorem radiusCylinder_chartObservation_partial_radial_budget
    {ui T : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C) (c : ℝ)
    (hT : T ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) :
    (∫ t in 0..T, (radiusCylinderChartRadialBoundary F C c t)^2) ≤
      Internal.boundaryObservation F C c C.a0 C.a1 := by
  let S := radiusCylinderBoundaryTime F C C.a1
  let R := radiusCylinderChartRadialBoundary F C c
  let E := radiusCylinderChartObservationDensity F C c
  have hFields := radiusCylinder_chartObservation_fields_continuousOn hSource hC c
  have hRI : IntervalIntegrable (fun t => (R t)^2) volume 0 T :=
    ((hFields.1.pow 2).mono (Set.Icc_subset_Icc le_rfl hT.2)).intervalIntegrable_of_Icc hT.1
  have hE0T := hFields.2.2.mono (Set.Icc_subset_Icc le_rfl hT.2)
  have hET : IntervalIntegrable E volume 0 T := hE0T.intervalIntegrable_of_Icc hT.1
  have hCompare : (∫ t in 0..T, (R t)^2) ≤ ∫ t in 0..T, E t := by
    apply intervalIntegral.integral_mono_on hT.1 hRI hET
    intro t _ht
    exact le_add_of_nonneg_right (sq_nonneg (radiusCylinderChartTangentialBoundary F C t))
  have hETS : IntervalIntegrable E volume T S :=
    (hFields.2.2.mono (Set.Icc_subset_Icc hT.1 le_rfl)).intervalIntegrable_of_Icc hT.2
  have hPositive : 0 ≤ ∫ t in T..S, E t := by
    apply intervalIntegral.integral_nonneg hT.2
    intro t _ht
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hAdd := intervalIntegral.integral_add_adjacent_intervals hET hETS
  have hWhole := radiusCylinder_boundaryObservation_chart hSource hC c
  change (∫ t in 0..S, E t) = Internal.boundaryObservation F C c C.a0 C.a1 at hWhole
  change (∫ t in 0..T, (R t)^2) ≤ Internal.boundaryObservation F C c C.a0 C.a1
  linarith only [hCompare,hPositive,hAdd,hWhole]

end ExtensionPrinciple.Proofs
