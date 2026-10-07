import ExtensionPrinciple.Proofs.ThresholdPreliminaryFlux
import ExtensionPrinciple.Proofs.ThresholdObservationConstants
import ExtensionPrinciple.Proofs.ThresholdSmallScalarObservation
import ExtensionPrinciple.Proofs.ThresholdAbsoluteScalarComparison
import Mathlib.Tactic

/-! Threshold observation on the original punctured triangle, latest
TeX1030–1150. Every branch premise is discharged using the literal constants,
the internally proved preliminary flux lower bound and scalar alternatives. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_threshold_observation
    {ui κ K ε : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (hε : 0 < ε)
    (hLower : ε ≤ 2*Internal.boundaryTrace C F.m C.a0/C.radius)
    (hUpper : 2*Internal.boundaryTrace C F.m C.a0/C.radius ≤ 1-κ)
    (hDuration : Internal.boundaryDuration F C C.a0 C.a1 =
      thresholdObservationDuration (κ/8) K ε*C.radius) (c : ℝ) :
    let δ := κ/8
    let c0 := thresholdPreliminaryFluxConstant δ
    let D := thresholdObservationDuration δ K ε
    let η := thresholdObservationAmplitude c0 ε D
    let e := thresholdObservationScale c0 ε K D η
    e*C.radius < Internal.boundaryObservation F C c C.a0 C.a1 := by
  dsimp only
  let δ := κ/8
  let c0 := thresholdPreliminaryFluxConstant δ
  let D := thresholdObservationDuration δ K ε
  let η := thresholdObservationAmplitude c0 ε D
  let e := thresholdObservationScale c0 ε K D η
  change e*C.radius < Internal.boundaryObservation F C c C.a0 C.a1
  have hδ : 0 < δ := div_pos hκ (by norm_num)
  have hc0 : 0 < c0 := (threshold_preliminary_flux_constant_bounds hδ).1
  obtain ⟨_hProduct,_hD,hD2,hDK,hDLog,hη,hηSq,_he,hEFirst,hESecond,hEThird⟩ :=
    thresholdObservationConstants_properties hδ hc0 hK hε
  have hL : 0 < C.radius := hC.2.1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  by_contra hn
  have hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤ e*C.radius :=
    le_of_not_gt hn
  have hObservationFirst : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      η^2/(16*K)*C.radius :=
    hObservation.trans (mul_le_mul_of_nonneg_right hEFirst hL.le)
  have hObservationSecond : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      c0*ε^3/(16*(1+6*D^2))*C.radius :=
    hObservation.trans (mul_le_mul_of_nonneg_right hESecond hL.le)
  have hPreliminaryDuration : (1+Real.log (2/(ε*(κ/8))))*C.radius ≤
      Internal.boundaryDuration F C C.a0 C.a1 := by
    calc
      _ ≤ D*C.radius := mul_le_mul_of_nonneg_right hDLog hL.le
      _ = _ := hDuration.symm
  have hFluxLower := source_radiusCylinder_preliminary_total_flux_lower_bound
    hSource hC hGeometry hκ hε hLower hUpper hPreliminaryDuration
  by_cases hSmall : |radiusCylinderChartShiftedBoundary F C c 0| < η*C.radius
  · have hFluxUpper := source_radiusCylinder_small_scalar_observation_flux_bound
      hSource hC c η D c0 ε hη.le hD2 hc0 hε hDuration hSmall.le hηSq.le hObservationSecond
    have hMass := (le_div_iff₀ hL).mp hLower
    have hScaled := mul_le_mul_of_nonneg_left hMass
      (mul_nonneg hc0.le (sq_nonneg ε))
    have hPositive := mul_pos (mul_pos hc0 (pow_pos hε 3)) hL
    nlinarith only [hFluxLower,hFluxUpper,hScaled,hPositive]
  · have hInitial : η*C.radius ≤ |radiusCylinderChartShiftedBoundary F C c 0| :=
      le_of_not_gt hSmall
    have hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1 := by
      calc
        _ ≤ D*C.radius := mul_le_mul_of_nonneg_right (by linarith only [hDK]) hL.le
        _ = _ := hDuration.symm
    have hEnergy : K*Internal.boundaryObservation F C c C.a0 C.a1 ≤ C.radius := by
      have hThird : Internal.boundaryObservation F C c C.a0 C.a1 ≤ (1/K)*C.radius :=
        hObservation.trans (mul_le_mul_of_nonneg_right hEThird hL.le)
      calc
        _ ≤ K*((1/K)*C.radius) := mul_le_mul_of_nonneg_left hThird hKpos.le
        _ = C.radius := by field_simp [ne_of_gt hKpos]
    exact source_radiusCylinder_large_absolute_boundary_impossible
      hSource hC hGeometry hκ hη hK c hBudget hInitial hObservationFirst hEnergy

end ExtensionPrinciple.Proofs
