import ExtensionPrinciple.Proofs.SmallObservationChargeEstimate
import ExtensionPrinciple.Proofs.ClosedIntervalDerivativeEnergy

/-! Actual source increment estimate for the boundary coefficient,
latest TeX 1335–1336. The interval derivative and its square budget are both
produced internally from the source and the certified radius cylinder. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_radiusCylinder_boundaryCoefficient_increment
    {ui κ K : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hK : 1 ≤ K) (c : ℝ)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    {σ s : ℝ}
    (hσ : σ ∈ Set.Icc (K*C.radius) (radiusCylinderBoundaryTime F C C.a1))
    (hs : s ∈ Set.Icc (K*C.radius) (radiusCylinderBoundaryTime F C C.a1))
    (hσs : σ ≤ s) :
    |radiusCylinderBoundaryCoefficient F C c σ -
        radiusCylinderBoundaryCoefficient F C c s| ≤
      Real.sqrt (3*(1+K)*(s-σ)*Internal.boundaryObservation F C c C.a0 C.a1) := by
  let S := radiusCylinderBoundaryTime F C C.a1
  let L := K*C.radius
  let J := Set.Icc L S
  let β := radiusCylinderBoundaryCoefficientSlope F C c
  have hStart : 0 ≤ L := mul_nonneg (zero_le_one.trans hK) hC.2.1.le
  have hS : 0 ≤ S := (radiusCylinder_coordinate_inverse_properties hSource hC).1.1.le
  have hDuration := radiusCylinder_boundaryDuration_eq_time_difference hSource hC
    (a := C.a0) (b := C.a1) ⟨le_rfl,hC.1.le⟩ ⟨hC.1.le,le_rfl⟩ hC.1.le
  rw [(radiusCylinder_chart_boundary_normalization hSource hC).1,sub_zero] at hDuration
  have hSpan : L ≤ S := hBudget.trans_eq hDuration
  have hSubset : J ⊆ Set.Icc 0 S := Set.Icc_subset_Icc hStart le_rfl
  have hFields := radiusCylinder_chartObservation_fields_continuousOn hSource hC c
  have hR : ContinuousOn (radiusCylinderChartRadialBoundary F C c) (Set.Icc 0 S) := hFields.1
  have hG : ContinuousOn (radiusCylinderChartTangentialBoundary F C) (Set.Icc 0 S) :=
    hFields.2.1
  have hAxis := source_radiusCylinder_late_axis_slope_calculus hSource hC hGeometry hK
  have hγ : ContinuousOn (radiusCylinderChartAxisTime F C) J :=
    (radiusCylinder_chartAxis_properties hSource hC).1.continuousOn.mono hSubset
  have hMap : Set.MapsTo (radiusCylinderChartAxisTime F C) J (Set.Icc 0 S) := by
    intro x hx
    have h := hAxis.2 x hx
    exact ⟨h.2.2.2.1,h.2.2.2.2.le.trans hx.2⟩
  have hMoving : ContinuousOn
      (fun x => radiusCylinderChartRadialBoundary F C c
        (radiusCylinderChartAxisTime F C x) * radiusCylinderChartAxisSlope F C x) J :=
    (hR.comp hγ hMap).mul hAxis.1
  have hβContinuous : ContinuousOn β J :=
    ((hG.mono hSubset).sub (hR.mono hSubset)).add hMoving
  have hDeriv : ∀ x ∈ J,
      HasDerivWithinAt (radiusCylinderBoundaryCoefficient F C c) (β x) J x := by
    intro x hx
    exact source_radiusCylinder_boundaryCoefficientSlope_is_derivative
      hSource hC hGeometry hK c (by simpa only [J,L,S] using hx)
  have hEnergy := source_radiusCylinder_boundaryCoefficient_square_integral_bound
    hSource hC hGeometry hK c hBudget
  have hIncrement := closedInterval_derivative_energy_increment
    (a := L) (b := S) (x := σ) (y := s)
    hσ.1 hσs hs.2 hDeriv hβContinuous hEnergy
  calc
    |radiusCylinderBoundaryCoefficient F C c σ -
        radiusCylinderBoundaryCoefficient F C c s| ≤
      Real.sqrt ((s-σ)*(3*(1+K)*Internal.boundaryObservation F C c C.a0 C.a1)) :=
        (by simpa only [abs_sub_comm] using hIncrement)
    _ = Real.sqrt (3*(1+K)*(s-σ)*Internal.boundaryObservation F C c C.a0 C.a1) := by
      congr 1
      ring

end ExtensionPrinciple.Proofs
