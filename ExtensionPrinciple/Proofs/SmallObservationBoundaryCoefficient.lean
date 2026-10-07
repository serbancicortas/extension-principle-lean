import ExtensionPrinciple.Proofs.ClosedIntervalPrimitiveDerivative
import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation
import ExtensionPrinciple.Proofs.CylinderChartAxisIdentity
import ExtensionPrinciple.Proofs.CylinderChartDomain

/-! The actual boundary coefficient and its endpoint-safe derivative,
latest TeX1214–1233. The axis curve, slope and boundary derivatives are
proved source/chart quantities; no auxiliary boundary function is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Literal source coefficient `a(s)` in the one fixed normalized chart. -/
def radiusCylinderBoundaryCoefficient (F : NullFields) (C : Internal.RadiusCylinder)
    (c s : ℝ) : ℝ :=
  radiusCylinderChartShiftedBoundary F C c s -
    ∫ σ in radiusCylinderChartAxisTime F C s..s,
      radiusCylinderChartRadialBoundary F C c σ

/-- Literal chart slope of the actual axis. -/
def radiusCylinderChartAxisSlope (F : NullFields) (C : Internal.RadiusCylinder)
    (s : ℝ) : ℝ :=
  let u := radiusCylinderOutgoingTimeInverse F C s;
  -(radiusCylinderOutgoingRate F C u u) / radiusCylinderIncomingRate F C u u

theorem source_radiusCylinder_boundaryCoefficient_hasDerivWithinAt
    {ui κ K s : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hK : 1 ≤ K) (c : ℝ)
    (hs : s ∈ Set.Icc (K*C.radius) (radiusCylinderBoundaryTime F C C.a1)) :
    HasDerivWithinAt (radiusCylinderBoundaryCoefficient F C c)
      (radiusCylinderChartTangentialBoundary F C s - radiusCylinderChartRadialBoundary F C c s +
        radiusCylinderChartRadialBoundary F C c (radiusCylinderChartAxisTime F C s) *
          radiusCylinderChartAxisSlope F C s)
      (Set.Icc (K*C.radius) (radiusCylinderBoundaryTime F C C.a1)) s := by
  let S := radiusCylinderBoundaryTime F C C.a1
  let J := Set.Icc (K*C.radius) S
  let γ := radiusCylinderChartAxisTime F C
  let R := radiusCylinderChartRadialBoundary F C c
  let P := fun t => ∫ x in 0..t,R x
  have hStart : 0 ≤ K*C.radius := mul_nonneg (zero_le_one.trans hK) hC.2.1.le
  have hSubset : J ⊆ Set.Icc 0 S := Set.Icc_subset_Icc hStart le_rfl
  have hS : 0 ≤ S := (radiusCylinder_coordinate_inverse_properties hSource hC).1.1.le
  have hR : ContinuousOn R (Set.Icc 0 S) :=
    (radiusCylinder_chartObservation_fields_continuousOn hSource hC c).1
  have hγMap : Set.MapsTo γ J (Set.Icc 0 S) := by
    intro x hx
    exact ⟨radiusCylinder_late_axis_nonnegative hSource hC hGeometry (hSubset hx) hx.1,
      ((radiusCylinder_chartAxis_timeSlice hSource hC x (hSubset hx)).1.le).trans hx.2⟩
  have hAxis := (radiusCylinder_late_axis_slope_identity hSource hC hGeometry
    (hSubset hs) hs.1).1.mono hSubset
  have hPrimitive := (continuousOn_closed_interval_primitive_hasDerivWithinAt hS hR
    (hSubset hs)).mono hSubset
  have hPrimitiveγ := continuousOn_closed_interval_primitive_hasDerivWithinAt hS hR (hγMap hs)
  have hComposite := hPrimitiveγ.comp s hAxis hγMap
  have hBoundary := (radiusCylinder_chartShiftedBoundary_hasDerivWithinAt hSource hC c
    (hSubset hs)).mono hSubset
  have hDerivative := (hBoundary.sub hPrimitive).add hComposite
  have hEq : ∀ x ∈ J, radiusCylinderBoundaryCoefficient F C c x =
      radiusCylinderChartShiftedBoundary F C c x - P x + P (γ x) := by
    intro x hx
    have hγx := hγMap hx
    have hγLe : γ x ≤ x := (radiusCylinder_chartAxis_timeSlice hSource hC x (hSubset hx)).1.le
    have hFirst : IntervalIntegrable R volume 0 (γ x) :=
      (hR.mono (Set.Icc_subset_Icc le_rfl hγx.2)).intervalIntegrable_of_Icc hγx.1
    have hSecond : IntervalIntegrable R volume (γ x) x :=
      (hR.mono (Set.Icc_subset_Icc hγx.1 hx.2)).intervalIntegrable_of_Icc hγLe
    have hAdd := intervalIntegral.integral_add_adjacent_intervals hFirst hSecond
    dsimp [radiusCylinderBoundaryCoefficient,P,γ,R] at hAdd ⊢
    linarith only [hAdd]
  exact hDerivative.congr_of_mem hEq hs

end ExtensionPrinciple.Proofs
