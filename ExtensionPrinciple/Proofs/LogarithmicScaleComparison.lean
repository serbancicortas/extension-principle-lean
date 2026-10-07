import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Scalar scale comparison used in the P15 parameter choice,
latest TeX 1505–1519. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter
open scoped Topology

/-- A cubic logarithm grows more slowly than the scale. -/
theorem one_add_log_cube_div_scale_tendsto_zero :
    Tendsto (fun ell : ℝ => (1+Real.log ell)^3/ell) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
  have h1 : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ => (Real.log x)^2/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h3 : Tendsto (fun x : ℝ => (Real.log x)^3/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  have hsum : Tendsto
      (fun x : ℝ => 1/x + 3*(Real.log x/x) + 3*((Real.log x)^2/x) +
        (Real.log x)^3/x) atTop (𝓝 0) := by
    simpa only [add_assoc, mul_zero, zero_add, add_zero] using
      h0.add ((h1.const_mul 3).add ((h2.const_mul 3).add h3))
  have hEq : (fun x : ℝ => (1+Real.log x)^3/x) =
      (fun x => 1/x + 3*(Real.log x/x) + 3*((Real.log x)^2/x) +
        (Real.log x)^3/x) := by
    funext x
    ring
  rw [hEq]
  exact hsum

/-- Beyond any prescribed scale, a fixed multiple of the cubic logarithmic
profile is smaller than any positive target. -/
theorem exists_large_logarithmic_scale
    {B ell₀ η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    ∃ ell : ℝ, max 64 ell₀ ≤ ell ∧
      B*(1+Real.log ell)^3/ell < η := by
  have hLimit := one_add_log_cube_div_scale_tendsto_zero
  have hEventually : ∀ᶠ ell : ℝ in atTop,
      (1+Real.log ell)^3/ell < η/B :=
    hLimit.eventually (Iio_mem_nhds (div_pos hη hB))
  obtain ⟨R,hR⟩ := eventually_atTop.1 hEventually
  let ell := max (max 64 ell₀) R
  have hThreshold : max 64 ell₀ ≤ ell := le_max_left _ _
  have hRell : R ≤ ell := le_max_right _ _
  have hProfile : (1+Real.log ell)^3/ell < η/B := hR ell hRell
  refine ⟨ell,hThreshold,?_⟩
  calc
    B*(1+Real.log ell)^3/ell = B*((1+Real.log ell)^3/ell) := by
      rw [mul_div_assoc]
    _ < B*(η/B) := mul_lt_mul_of_pos_left hProfile hB
    _ = η := by field_simp

end ExtensionPrinciple.Proofs
