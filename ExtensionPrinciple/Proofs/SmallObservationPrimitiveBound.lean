import ExtensionPrinciple.Proofs.SubintervalSquareObservation
import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation
import ExtensionPrinciple.Proofs.CylinderLateRadiusComparison

/-! The source primitive estimate on the actual late incoming chart slice,
latest TeX1227–1239. The axis label and radius comparison are produced P07
facts, and the square integral is bounded by the literal source observation. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_radiusCylinder_late_boundary_primitive_bound
    {ui κ K s t : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hK : 1 ≤ K) (c : ℝ)
    (hq : (s,t) ∈ radiusCylinderChartPoints (originalTriangle ui) F C)
    (hLate : K*C.radius ≤ s) :
    |∫ σ in radiusCylinderChartAxisTime F C s..t,
        radiusCylinderChartRadialBoundary F C c σ| ≤
      Real.sqrt (K*radiusCylinderChartRadius F C s t*
        Internal.boundaryObservation F C c C.a0 C.a1) := by
  let γ := radiusCylinderChartAxisTime F C s
  let S := radiusCylinderBoundaryTime F C C.a1
  let R := radiusCylinderChartRadialBoundary F C c
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  have hChart := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hq
  have hγ : 0 ≤ γ := radiusCylinder_late_axis_nonnegative hSource hC hGeometry hChart.1 hLate
  have hγt : γ ≤ t := hChart.2.1
  have htS : t ≤ S := hChart.2.2.trans hChart.1.2
  have hR : ContinuousOn R (Set.Icc 0 S) :=
    (radiusCylinder_chartObservation_fields_continuousOn hSource hC c).1
  have hS : 0 ≤ S := (radiusCylinder_coordinate_inverse_properties hSource hC).1.1.le
  have hBudget : (∫ σ in 0..S,(R σ)^2) ≤ E :=
    radiusCylinder_chartObservation_partial_radial_budget hSource hC c ⟨hS,le_rfl⟩
  have hSquaresNonneg : 0 ≤ ∫ σ in 0..S,(R σ)^2 :=
    intervalIntegral.integral_nonneg hS (fun σ _ => sq_nonneg _)
  have hE : 0 ≤ E := hSquaresNonneg.trans hBudget
  have hCS := subinterval_integral_sq_le_full_square hγ hγt htS hR
  have hWidth : t-γ ≤ K*radiusCylinderChartRadius F C s t := by
    have hLower := (radiusCylinder_chartLate_radius_bounds hSource hC hGeometry hq hLate).1
    have h := (div_le_iff₀ (zero_lt_one.trans_le hK)).1 hLower
    simpa only [mul_comm] using h
  have hSquare : (∫ σ in γ..t,R σ)^2 ≤ K*radiusCylinderChartRadius F C s t*E :=
    hCS.trans ((mul_le_mul_of_nonneg_left hBudget (sub_nonneg.mpr hγt)).trans
      (mul_le_mul_of_nonneg_right hWidth hE))
  have hRoot := Real.sqrt_le_sqrt hSquare
  simpa only [Real.sqrt_sq_eq_abs] using hRoot

end ExtensionPrinciple.Proofs
