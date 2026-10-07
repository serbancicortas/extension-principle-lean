import ExtensionPrinciple.Proofs.ClosedIntervalPrimitiveDerivative
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! The actual primitive quotient is interval-integrable on a finite
positive interval, latest TeX lines 1405–1420. Boundedness is proved from
continuity of the source integrand; no continuity at the singular endpoint
of the quotient is asserted. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem primitive_over_radius_square_intervalIntegrable
    {B : ℝ} {f : ℝ → ℝ} (hB : 0 < B)
    (hf : ContinuousOn f (Set.Icc 0 B)) :
    let P : ℝ → ℝ := fun x => ∫ t in 0..x, f t
    IntervalIntegrable (fun x => (P x / x)^2) volume 0 B := by
  let P : ℝ → ℝ := fun x => ∫ t in 0..x, f t
  have hB0 : 0 ≤ B := hB.le
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hCnonneg : 0 ≤ C :=
    (norm_nonneg (f 0)).trans (hC 0 ⟨le_rfl,hB0⟩)
  have hPderiv : ∀ x ∈ Set.Icc 0 B,
      HasDerivWithinAt P (f x) (Set.Icc 0 B) x := by
    intro x hx
    have h := continuousOn_closed_interval_primitive_hasDerivWithinAt
      hB0 hf hx
    change HasDerivWithinAt P (f x) (Set.Icc 0 B) x at h
    exact h
  have hPcont : ContinuousOn P (Set.Icc 0 B) := by
    intro x hx
    exact (hPderiv x hx).continuousWithinAt
  have hQuotientCont : ContinuousOn (fun x => P x / x) (Set.Ioc 0 B) := by
    apply (hPcont.mono Set.Ioc_subset_Icc_self).div continuousOn_id
    intro x hx
    exact ne_of_gt hx.1
  have hQcont : ContinuousOn (fun x => (P x / x)^2) (Set.Ioc 0 B) :=
    hQuotientCont.pow 2
  have hCbound : ∀ x ∈ Set.Ioc 0 B, |P x / x| ≤ C := by
    intro x hx
    have hPrimitiveNorm : ‖P x‖ ≤ C*x := by
      have hIntegral := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := x) (C := C) (f := f) (by
          intro y hy
          have hy' : y ∈ Set.Ioc 0 x := by
            simpa only [Set.uIoc_of_le hx.1.le] using hy
          exact hC y ⟨hy'.1.le,hy'.2.trans hx.2⟩)
      simpa [P, abs_of_pos hx.1] using hIntegral
    rw [abs_div, abs_of_pos hx.1]
    exact (div_le_iff₀ hx.1).2 (by simpa only [Real.norm_eq_abs] using hPrimitiveNorm)
  have hQbound : ∀ x ∈ Set.Ioc 0 B, ‖(P x / x)^2‖ ≤ C^2 := by
    intro x hx
    have hsquare : (P x / x)^2 ≤ C^2 := by
      have h := pow_le_pow_left₀ (abs_nonneg (P x / x)) (hCbound x hx) 2
      simpa only [sq_abs] using h
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (P x / x))] using hsquare
  have hBoundAE : ∀ᵐ x ∂volume.restrict (Set.Ioc 0 B),
      ‖(P x / x)^2‖ ≤ C^2 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with x hx
    exact hQbound x hx
  have hAEStrong : AEStronglyMeasurable (fun x => (P x / x)^2)
      (volume.restrict (Set.Ioc 0 B)) :=
    hQcont.aestronglyMeasurable measurableSet_Ioc
  have hIntegrableOn : IntegrableOn (fun x => (P x / x)^2)
      (Set.Ioc 0 B) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top hAEStrong (C^2) hBoundAE
  change IntervalIntegrable (fun x => (P x / x)^2) volume 0 B
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hB0).2 hIntegrableOn

end ExtensionPrinciple.Proofs
