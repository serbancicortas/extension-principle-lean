import ExtensionPrinciple.Proofs.SmallObservationAxisSlope
import ExtensionPrinciple.Proofs.MovingEndpointSquareIntegral
import ExtensionPrinciple.Proofs.BoundaryTimeDuration

/-! The actual boundary-coefficient derivative energy bound, latest
TeX1221–1233. Every regularity, slope and square budget is produced from the
source solution and certified cylinder; no charge estimate is a premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The literal derivative coefficient already certified by the source
boundary-coefficient derivative theorem on the late chart interval. -/
def radiusCylinderBoundaryCoefficientSlope (F : NullFields) (C : Internal.RadiusCylinder)
    (c s : ℝ) : ℝ :=
  radiusCylinderChartTangentialBoundary F C s - radiusCylinderChartRadialBoundary F C c s +
    radiusCylinderChartRadialBoundary F C c (radiusCylinderChartAxisTime F C s) *
      radiusCylinderChartAxisSlope F C s

theorem source_radiusCylinder_boundaryCoefficientSlope_is_derivative
    {ui κ K : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hK : 1 ≤ K) (c : ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc (K*C.radius) (radiusCylinderBoundaryTime F C C.a1)) :
    HasDerivWithinAt (radiusCylinderBoundaryCoefficient F C c)
      (radiusCylinderBoundaryCoefficientSlope F C c s)
      (Set.Icc (K*C.radius) (radiusCylinderBoundaryTime F C C.a1)) s := by
  exact source_radiusCylinder_boundaryCoefficient_hasDerivWithinAt
    hSource hC hGeometry hK c hs

theorem source_radiusCylinder_boundaryCoefficient_square_integral_bound
    {ui κ K : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hK : 1 ≤ K) (c : ℝ)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1) :
    (∫ s in K*C.radius..radiusCylinderBoundaryTime F C C.a1,
      (radiusCylinderBoundaryCoefficientSlope F C c s)^2) ≤
        3*(1+K)*Internal.boundaryObservation F C c C.a0 C.a1 := by
  let S := radiusCylinderBoundaryTime F C C.a1
  let L := K*C.radius
  let J := Set.Icc L S
  let R := radiusCylinderChartRadialBoundary F C c
  let G := radiusCylinderChartTangentialBoundary F C
  let γ := radiusCylinderChartAxisTime F C
  let Γ := radiusCylinderChartAxisSlope F C
  let H := fun s => R (γ s)*Γ s
  let β := radiusCylinderBoundaryCoefficientSlope F C c
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  have hStart : 0 ≤ L := mul_nonneg (zero_le_one.trans hK) hC.2.1.le
  have hS : 0 ≤ S := (radiusCylinder_coordinate_inverse_properties hSource hC).1.1.le
  have hDuration := radiusCylinder_boundaryDuration_eq_time_difference hSource hC
    (a := C.a0) (b := C.a1) ⟨le_rfl,hC.1.le⟩ ⟨hC.1.le,le_rfl⟩ hC.1.le
  rw [(radiusCylinder_chart_boundary_normalization hSource hC).1,sub_zero] at hDuration
  have hSpan : L ≤ S := hBudget.trans_eq hDuration
  have hSubset : J ⊆ Set.Icc 0 S := Set.Icc_subset_Icc hStart le_rfl
  have hFields := radiusCylinder_chartObservation_fields_continuousOn hSource hC c
  have hR : ContinuousOn R (Set.Icc 0 S) := hFields.1
  have hG : ContinuousOn G (Set.Icc 0 S) := hFields.2.1
  have hAxis := source_radiusCylinder_late_axis_slope_calculus hSource hC hGeometry hK
  have hγ : ContinuousOn γ J :=
    (radiusCylinder_chartAxis_properties hSource hC).1.continuousOn.mono hSubset
  have hMap : Set.MapsTo γ J (Set.Icc 0 S) := by
    intro s hs
    have h := hAxis.2 s hs
    exact ⟨h.2.2.2.1,h.2.2.2.2.le.trans hs.2⟩
  have hMoving := moving_endpoint_square_integral_le hSpan hγ hAxis.1 hR hMap
    (fun s hs => (hAxis.2 s hs).1)
    (fun s hs => ⟨(hAxis.2 s hs).2.1.le,(hAxis.2 s hs).2.2.1⟩)
  have hRadialBudget : (∫ s in 0..S,(R s)^2) ≤ E :=
    radiusCylinder_chartObservation_partial_radial_budget hSource hC c ⟨hS,le_rfl⟩
  have hHBound : (∫ s in L..S,(H s)^2) ≤ K*E :=
    hMoving.trans (mul_le_mul_of_nonneg_left hRadialBudget (zero_le_one.trans hK))
  have hGR : ContinuousOn (fun s => (G s)^2+(R s)^2) (Set.Icc 0 S) :=
    (hG.pow 2).add (hR.pow 2)
  have hGRInt : IntervalIntegrable (fun s => (G s)^2+(R s)^2) volume 0 S :=
    hGR.intervalIntegrable_of_Icc hS
  have hGRBound := intervalIntegral.integral_mono_interval hStart hSpan le_rfl
    (Filter.Eventually.of_forall (fun s => add_nonneg (sq_nonneg (G s)) (sq_nonneg (R s)))) hGRInt
  have hObs := radiusCylinder_boundaryObservation_chart hSource hC c
  have hFullObs : (∫ s in 0..S,(G s)^2+(R s)^2) = E := by
    simpa only [S,E,G,R,radiusCylinderChartObservationDensity,radiusCylinderChartRadialBoundary,
      radiusCylinderChartTangentialBoundary,Internal.boundaryTrace,add_comm] using hObs
  have hGRBudget : (∫ s in L..S,(G s)^2+(R s)^2) ≤ E := hGRBound.trans_eq hFullObs
  have hH : ContinuousOn H J := (hR.comp hγ hMap).mul hAxis.1
  have hβ : ContinuousOn β J := ((hG.mono hSubset).sub (hR.mono hSubset)).add hH
  have hSum : ContinuousOn (fun s => (G s)^2+(R s)^2+(H s)^2) J :=
    (hGR.mono hSubset).add (hH.pow 2)
  have hβInt : IntervalIntegrable (fun s => (β s)^2) volume L S :=
    (hβ.pow 2).intervalIntegrable_of_Icc hSpan
  have hSumInt : IntervalIntegrable (fun s => 3*((G s)^2+(R s)^2+(H s)^2)) volume L S :=
    (continuousOn_const.mul hSum).intervalIntegrable_of_Icc hSpan
  have hCompare := intervalIntegral.integral_mono_on hSpan hβInt hSumInt (by
    intro s hs
    change (G s-R s+H s)^2 ≤ 3*((G s)^2+(R s)^2+(H s)^2)
    nlinarith only [sq_nonneg (G s+R s),sq_nonneg (G s-H s),sq_nonneg (R s+H s)])
  have hGRLateInt : IntervalIntegrable (fun s => (G s)^2+(R s)^2) volume L S :=
    (hGR.mono hSubset).intervalIntegrable_of_Icc hSpan
  have hHLateInt : IntervalIntegrable (fun s => (H s)^2) volume L S :=
    (hH.pow 2).intervalIntegrable_of_Icc hSpan
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hGRLateInt hHLateInt] at hCompare
  nlinarith only [hCompare,hGRBudget,hHBound]

end ExtensionPrinciple.Proofs
