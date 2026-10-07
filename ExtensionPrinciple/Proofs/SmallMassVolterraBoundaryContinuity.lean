import ExtensionPrinciple.Proofs.SmallObservationChargeEstimate
import ExtensionPrinciple.Proofs.SmallMassVolterraRegularity
import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation

/-! Continuity of the actual charge and radial primitive on the entered
source region, latest TeX 1320–1340. A clamped extension is used only to
invoke ordinary parametric interval-integral continuity; it agrees with the
source radial trace throughout its certified closed interval. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_smallMassVolterraRegion_charge_and_radialPrimitive_continuousOn
    {ui κ K b0 : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hK : 1 ≤ K) (hb0 : 0 < b0) (c : ℝ) :
    ContinuousOn (fun p : Point => radiusCylinderBoundaryCoefficient F C c p.1)
        (smallMassVolterraRegion ui F C K b0) ∧
      ContinuousOn (fun p : Point =>
        ∫ σ in radiusCylinderChartAxisTime F C p.1..p.2,
          radiusCylinderChartRadialBoundary F C c σ)
        (smallMassVolterraRegion ui F C K b0) := by
  let T := radiusCylinderBoundaryTime F C C.a1
  let J := Set.Icc (K*C.radius) T
  let S := smallMassVolterraRegion ui F C K b0
  let γ := radiusCylinderChartAxisTime F C
  let R := radiusCylinderChartRadialBoundary F C c
  let clamp : ℝ → ℝ := fun x => min T (max 0 x)
  have hT : 0 ≤ T := (radiusCylinder_coordinate_inverse_properties hSource hC).1.1.le
  have hClampContinuous : Continuous clamp :=
    continuous_const.min (continuous_const.max continuous_id)
  have hClampRange : ∀ x, clamp x ∈ Set.Icc 0 T := by
    intro x
    exact ⟨le_min hT (le_max_left 0 x), min_le_left T (max 0 x)⟩
  have hClampEq : ∀ x ∈ Set.Icc 0 T, clamp x = x := by
    intro x hx
    dsimp [clamp]
    rw [max_eq_right hx.1, min_eq_right hx.2]
  have hChartFields := radiusCylinder_chartObservation_fields_continuousOn hSource hC c
  have hR : ContinuousOn R (Set.Icc 0 T) := by
    simpa only [R,T] using hChartFields.1
  have hGamma : ContinuousOn γ (Set.Icc 0 T) := by
    simpa only [γ,T] using (radiusCylinder_chartAxis_properties hSource hC).1.continuousOn
  have hRExtOn : ContinuousOn (fun x => R (clamp x)) Set.univ :=
    hR.comp hClampContinuous.continuousOn (fun x _ => hClampRange x)
  have hGammaExtOn : ContinuousOn (fun x => γ (clamp x)) Set.univ :=
    hGamma.comp hClampContinuous.continuousOn (fun x _ => hClampRange x)
  have hRExt : Continuous (fun x => R (clamp x)) := continuousOn_univ.mp hRExtOn
  have hGammaExt : Continuous (fun x => γ (clamp x)) :=
    continuousOn_univ.mp hGammaExtOn
  have hRExtAgree : ∀ x ∈ Set.Icc 0 T, R (clamp x) = R x := by
    intro x hx
    rw [hClampEq x hx]
  have hGammaExtAgree : ∀ x ∈ Set.Icc 0 T, γ (clamp x) = γ x := by
    intro x hx
    rw [hClampEq x hx]
  have hParam : Continuous (Function.uncurry
      (fun p : Point => fun x : ℝ => R (clamp x))) :=
    hRExt.comp continuous_snd
  have hUpper : Continuous (fun p : Point => ∫ x in (0:ℝ)..p.2, R (clamp x)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hParam continuous_snd
  have hGammaParam : Continuous (fun p : Point => γ (clamp p.1)) :=
    hGammaExt.comp continuous_fst
  have hLower : Continuous (fun p : Point =>
      ∫ x in (0:ℝ)..γ (clamp p.1), R (clamp x)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hParam hGammaParam
  let PExt : Point → ℝ := fun p =>
    (∫ x in (0:ℝ)..p.2, R (clamp x)) -
      ∫ x in (0:ℝ)..γ (clamp p.1), R (clamp x)
  have hPExt : Continuous PExt := by
    change Continuous (fun p : Point =>
      (∫ x in (0:ℝ)..p.2, R (clamp x)) -
        ∫ x in (0:ℝ)..γ (clamp p.1), R (clamp x))
    exact hUpper.sub hLower
  have hPrimitiveEq : ∀ p ∈ S,
      (∫ x in γ p.1..p.2, R x) = PExt p := by
    intro p hp
    have hChart :=
      (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC p.1 p.2).mp hp.1
    have hpAxisLower : 0 ≤ γ p.1 := by
      have hLate : p.1 ∈ Set.Icc (K*C.radius) T :=
        ⟨hp.2.1.trans hChart.2.2,hChart.1.2⟩
      exact (source_radiusCylinder_late_axis_slope_calculus hSource hC hGeometry hK).2
        p.1 hLate |>.2.2.2.1
    have hpAxisUpper : γ p.1 ≤ p.2 := hChart.2.1
    have hpUpper : p.2 ≤ T := hChart.2.2.trans hChart.1.2
    have hpFirst : p.2 ∈ Set.Icc 0 T := ⟨hpAxisLower.trans hpAxisUpper,hpUpper⟩
    have hpSecond : γ p.1 ∈ Set.Icc 0 T := ⟨hpAxisLower,hpAxisUpper.trans hpUpper⟩
    have hActualExt :
        (∫ x in γ p.1..p.2, R x) = ∫ x in γ p.1..p.2, R (clamp x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hpAxisUpper] at hx
      have hxT : x ∈ Set.Icc 0 T :=
        ⟨hpAxisLower.trans hx.1,hx.2.trans hpUpper⟩
      exact (hRExtAgree x hxT).symm
    have hRInt : ∀ a b : ℝ, IntervalIntegrable (fun x => R (clamp x)) volume a b :=
      fun a b => hRExt.intervalIntegrable a b
    have hSplit := intervalIntegral.integral_interval_sub_left
      (hRInt 0 p.2) (hRInt 0 (γ p.1))
    calc
      (∫ x in γ p.1..p.2, R x) = ∫ x in γ p.1..p.2, R (clamp x) := hActualExt
      _ = (∫ x in (0:ℝ)..p.2, R (clamp x)) -
            ∫ x in (0:ℝ)..γ (clamp p.1), R (clamp x) := by
        rw [hGammaExtAgree p.1 hChart.1]
        exact hSplit.symm
      _ = PExt p := rfl
  have hPrimitive : ContinuousOn
      (fun p : Point => ∫ x in γ p.1..p.2, R x) S := by
    apply hPExt.continuousOn.congr
    intro p hp
    exact hPrimitiveEq p hp
  have hCoefficient : ContinuousOn
      (radiusCylinderBoundaryCoefficient F C c) J := by
    intro x hx
    exact (source_radiusCylinder_boundaryCoefficientSlope_is_derivative
      hSource hC hGeometry hK c (by simpa only [J,T] using hx)).continuousWithinAt
  have hFirstMap : Set.MapsTo (fun p : Point => p.1) S J := by
    intro p hp
    have hChart :=
      (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC p.1 p.2).mp hp.1
    exact ⟨hp.2.1.trans hChart.2.2,hChart.1.2⟩
  exact ⟨hCoefficient.comp continuousOn_fst hFirstMap,hPrimitive⟩

end ExtensionPrinciple.Proofs
