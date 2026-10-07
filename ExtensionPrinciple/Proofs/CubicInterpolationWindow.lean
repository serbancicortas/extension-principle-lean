import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Numerical radius-window estimate in the source cubic interpolation,
sole latest TeX765–774. All numerical premises are discharged from the
produced scalar constant and the actual positive radius in its consumer. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The source window d=R*A/(8*C0) is positive and short; its logarithmic
oscillation budget is at most A/2 throughout the entire closed window. -/
theorem cubicInterpolation_radius_window {R A C0 : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hC0 : 0 < C0) (hAC : A ≤ C0) :
    let d := R*A/(8*C0)
    0 < d ∧ d ≤ R/8 ∧ 0 < R-d ∧
      ∀ t ∈ Set.Icc (R-d) R, C0*Real.log (R/t) ≤ A/2 := by
  let d := R*A/(8*C0)
  have hDen : 0 < 8*C0 := mul_pos (by norm_num) hC0
  have hd : 0 < d := div_pos (mul_pos hR hA) hDen
  have hSmall : d ≤ R/8 := by
    dsimp [d]
    apply (div_le_iff₀ hDen).mpr
    calc
      R*A ≤ R*C0 := mul_le_mul_of_nonneg_left hAC hR.le
      _ = (R/8)*(8*C0) := by ring
  have hLeft : 0 < R-d := by linarith only [hR,hSmall]
  refine ⟨hd,hSmall,hLeft,?_⟩
  intro t ht
  have htPos : 0 < t := hLeft.trans_le ht.1
  have hQuarter : R/4 ≤ t := by linarith only [ht.1,hSmall,hR]
  have hGap : R-t ≤ d := by linarith only [ht.1]
  have hBudget : 2*C0*(R-t) ≤ A*t := by
    calc
      2*C0*(R-t) ≤ 2*C0*d := mul_le_mul_of_nonneg_left hGap (mul_pos (by norm_num) hC0).le
      _ = R*A/4 := by dsimp [d]; field_simp [ne_of_gt hC0]; ring
      _ ≤ A*t := by
        have h := mul_le_mul_of_nonneg_left hQuarter hA.le
        nlinarith only [h]
  have hLog := Real.log_le_sub_one_of_pos (div_pos hR htPos)
  have hScaled := mul_le_mul_of_nonneg_left hLog hC0.le
  have hRatio : C0*(R/t-1) ≤ A/2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply (mul_le_mul_iff_right₀ htPos).mp
    calc
      t*(C0*(R/t-1)*2) = 2*C0*(R-t) := by field_simp [ne_of_gt htPos]
      _ ≤ A*t := hBudget
      _ = t*A := mul_comm A t
  exact hScaled.trans hRatio

end ExtensionPrinciple.Proofs
