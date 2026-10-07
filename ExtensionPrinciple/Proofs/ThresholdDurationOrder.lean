import ExtensionPrinciple.Proofs.ThresholdObservationConstants
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! A coefficient depending only on the fixed data controls the duration
threshold's logarithmic growth, latest TeX1039–1043 and 1085–1090. -/

namespace ExtensionPrinciple.Proofs

/-- A positive order coefficient, fixed independently of epsilon. -/
noncomputable def thresholdDurationOrderCoefficient (δ K : ℝ) : ℝ :=
  |1 + Real.log (2 / δ)| + |K + 1| + 1

/-- The chosen duration is bounded by a fixed multiple of `1+|log ε|`. -/
theorem thresholdObservationDuration_log_growth
    {δ K ε : ℝ} (hδ : 0 < δ) (hK : 1 ≤ K) (hε : 0 < ε) :
    let C := thresholdDurationOrderCoefficient δ K
    0 < C ∧ K + 1 ≤ C ∧
      thresholdObservationDuration δ K ε ≤ C * (1 + |Real.log ε|) := by
  dsimp only
  let B := 1 + Real.log (2 / δ)
  let X := Real.log ε
  let C := |B| + |K + 1| + 1
  have hKplus : 0 ≤ K + 1 := by linarith
  have hKabs : |K + 1| = K + 1 := abs_of_nonneg hKplus
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hCgeB : |B| ≤ C := by
    dsimp [C]
    nlinarith only [abs_nonneg (K + 1)]
  have hCgeOne : 1 ≤ C := by
    dsimp [C]
    nlinarith only [abs_nonneg B, abs_nonneg (K + 1)]
  have hCgeK : K + 1 ≤ C := by
    dsimp [C]
    rw [hKabs]
    nlinarith only [abs_nonneg B]
  have hArgEq : 2 / (ε * δ) = (2 / δ) / ε := by
    field_simp [ne_of_gt hε, ne_of_gt hδ]
  have hLogSplit : Real.log (2 / (ε * δ)) = B - 1 - X := by
    rw [hArgEq, Real.log_div (ne_of_gt (div_pos (by norm_num) hδ)) (ne_of_gt hε)]
    dsimp [B,X]
    ring
  have hFirst : 1 + Real.log (2 / (ε * δ)) ≤ C * (1 + |X|) := by
    have hAbsSum : |B| + |X| ≤ C * (1 + |X|) := by
      calc
        |B| + |X| ≤ C + C * |X| :=
          add_le_add hCgeB (by
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right hCgeOne (abs_nonneg X))
        _ = C * (1 + |X|) := by ring
    have hnegX : -X ≤ |X| := by simpa only [abs_neg] using (le_abs_self (-X))
    calc
      1 + Real.log (2 / (ε * δ)) = B - X := by rw [hLogSplit]; dsimp [B,X]; ring
      _ ≤ |B| + |X| := by linarith [le_abs_self B,hnegX]
      _ ≤ C * (1 + |X|) := hAbsSum
  have hSecond : K + 1 ≤ C * (1 + |X|) := by
    calc
      K + 1 ≤ C := hCgeK
      _ ≤ C * (1 + |X|) := by
        nlinarith only [hCpos.le, mul_nonneg hCpos.le (abs_nonneg X)]
  refine ⟨hCpos,hCgeK,?_⟩
  dsimp [thresholdObservationDuration]
  exact max_le hFirst hSecond

end ExtensionPrinciple.Proofs
