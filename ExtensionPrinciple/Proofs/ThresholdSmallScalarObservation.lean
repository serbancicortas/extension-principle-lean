import ExtensionPrinciple.Proofs.ThresholdSmallScalarFlux
import ExtensionPrinciple.Proofs.BoundaryTimeDuration
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! The small-scalar branch converts the chart flux estimate into its source
observation form, latest TeX1085–1106. The branch bounds are explicit local
premises; the chart identities and interval integrability are derived here. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- On the small-initial-trace branch, the actual incoming plus outgoing
boundary flux is controlled by the source observation. -/
theorem source_radiusCylinder_small_scalar_observation_flux_bound
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (c η A c0 ε : ℝ)
    (hEta : 0 ≤ η) (hA : 2 ≤ A) (hC0 : 0 < c0) (hEps : 0 < ε)
    (hDuration : Internal.boundaryDuration F C C.a0 C.a1 = A * C.radius)
    (hInitial : |radiusCylinderChartShiftedBoundary F C c 0| ≤ η * C.radius)
    (hEtaSq : η ^ 2 ≤ c0 * ε ^ 3 / (96 * A))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      c0 * ε ^ 3 / (16 * (1 + 6 * A ^ 2)) * C.radius) :
    radiusCylinderIncomingFluxTotal F C + radiusCylinderOutgoingFluxTotal F C ≤
      c0 * ε ^ 3 * C.radius / 8 := by
  let T := radiusCylinderBoundaryTime F C C.a1
  let L := C.radius
  let R := radiusCylinderChartRadialBoundary F C c
  let G := radiusCylinderChartTangentialBoundary F C
  have hL : 0 < L := by dsimp [L]; exact hC.2.1
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hA
  have hNorm := radiusCylinder_chart_boundary_normalization hSource hC
  have hDurationTime := radiusCylinder_boundaryDuration_eq_time_difference hSource hC
    (a := C.a0) (b := C.a1) ⟨le_rfl,hC.1.le⟩ ⟨hC.1.le,le_rfl⟩ hC.1.le
  rw [hNorm.1, sub_zero] at hDurationTime
  have hT : T = A * L := by
    dsimp [T,L]
    exact hDurationTime.symm.trans hDuration
  have hTnonneg : 0 ≤ T := by rw [hT]; positivity
  have hFields := radiusCylinder_chartObservation_fields_continuousOn hSource hC c
  have hR : ContinuousOn R (Set.Icc 0 T) := by simpa [R,T] using hFields.1
  have hG : ContinuousOn G (Set.Icc 0 T) := by simpa [G,T] using hFields.2.1
  have hRI : IntervalIntegrable (fun s => (R s)^2) volume 0 T :=
    (hR.pow 2).intervalIntegrable_of_Icc hTnonneg
  have hGI : IntervalIntegrable (fun s => (G s)^2) volume 0 T :=
    (hG.pow 2).intervalIntegrable_of_Icc hTnonneg
  have hRnonneg : 0 ≤ ∫ s in 0..T, (R s)^2 := by
    apply intervalIntegral.integral_nonneg hTnonneg
    intro s _
    exact sq_nonneg _
  have hGnonneg : 0 ≤ ∫ s in 0..T, (G s)^2 := by
    apply intervalIntegral.integral_nonneg hTnonneg
    intro s _
    exact sq_nonneg _
  have hWhole := radiusCylinder_boundaryObservation_chart hSource hC c
  have hObservationSum :
      (∫ s in 0..T, (R s)^2) + (∫ s in 0..T, (G s)^2) =
        Internal.boundaryObservation F C c C.a0 C.a1 := by
    calc
      _ = ∫ s in 0..T, ((R s)^2 + (G s)^2) :=
        (intervalIntegral.integral_add hRI hGI).symm
      _ = ∫ s in 0..T, radiusCylinderChartObservationDensity F C c s := by
        apply intervalIntegral.integral_congr
        intro s hs
        simp [R,G,radiusCylinderChartObservationDensity,
          radiusCylinderChartRadialBoundary,radiusCylinderChartTangentialBoundary]
      _ = Internal.boundaryObservation F C c C.a0 C.a1 := by simpa [T] using hWhole
  have hFlux := source_radiusCylinder_small_scalar_flux_bound hSource hC c η hEta hInitial
  have hFluxBound :
      radiusCylinderIncomingFluxTotal F C + radiusCylinderOutgoingFluxTotal F C ≤
        3 * (∫ s in 0..T, (R s)^2) +
          (1 + 6 * (T/L)^2) * (∫ s in 0..T, (G s)^2) + 6*T*η^2 := by
    simpa [T,L,R,G] using hFlux
  have hCoeff : 0 ≤ 1 + 6*A^2 := by positivity
  have hCoeffLarge : 3 ≤ 1 + 6*A^2 := by nlinarith only [hA]
  have hEnergyPart :
      3 * (∫ s in 0..T, (R s)^2) +
        (1 + 6*A^2) * (∫ s in 0..T, (G s)^2) ≤
          (1 + 6*A^2) * Internal.boundaryObservation F C c C.a0 C.a1 := by
    rw [← hObservationSum]
    nlinarith only [hCoeffLarge,hRnonneg,hGnonneg]
  have hObservationPart :
      (1 + 6*A^2) * Internal.boundaryObservation F C c C.a0 C.a1 ≤
        c0 * ε^3 * L / 16 := by
    have hCoeffPos : 0 < 1 + 6*A^2 := by positivity
    have hScalePos : 0 < c0 * ε^3 := mul_pos hC0 (pow_pos hEps 3)
    calc
      _ ≤ (1 + 6*A^2) * (c0 * ε^3 / (16*(1+6*A^2)) * L) :=
        mul_le_mul_of_nonneg_left hObservation hCoeff
      _ = c0 * ε^3 * L / 16 := by
        field_simp [ne_of_gt hCoeffPos, ne_of_gt hScalePos]
  have hInitialPart : 6*A*L*η^2 ≤ c0 * ε^3 * L / 16 := by
    have hMul := mul_le_mul_of_nonneg_left hEtaSq (mul_nonneg hApos.le hL.le)
    calc
      6*A*L*η^2 = 6*(A*L*η^2) := by ring
      _ ≤ 6*(A*L*(c0*ε^3/(96*A))) := mul_le_mul_of_nonneg_left hMul (by norm_num)
      _ = c0*ε^3*L/16 := by
        field_simp [ne_of_gt hApos]
        ring
  have hTcoeff : T/L = A := by rw [hT]; field_simp [ne_of_gt hL]
  rw [hTcoeff] at hFluxBound
  calc
    radiusCylinderIncomingFluxTotal F C + radiusCylinderOutgoingFluxTotal F C ≤
        (1 + 6*A^2) * Internal.boundaryObservation F C c C.a0 C.a1 +
          6*T*η^2 := by
      exact hFluxBound.trans (add_le_add hEnergyPart le_rfl)
    _ = (1 + 6*A^2) * Internal.boundaryObservation F C c C.a0 C.a1 +
          6*A*L*η^2 := by rw [hT]; ring
    _ ≤ c0*ε^3*L/16 + c0*ε^3*L/16 := add_le_add hObservationPart hInitialPart
    _ = c0*ε^3*L/8 := by ring

end ExtensionPrinciple.Proofs
