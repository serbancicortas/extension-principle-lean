import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Literal small-scalar threshold constants from latest TeX1085–1090.
They are fixed from the real parameters before any cylinder or field data. -/

namespace ExtensionPrinciple.Proofs

/-- The paper's duration threshold `C_ε`. -/
noncomputable def thresholdObservationDuration (δ K ε : ℝ) : ℝ :=
  max (1 + Real.log (2 / (ε * δ))) (K + 1)

/-- The paper's initial-trace threshold `η`. -/
noncomputable def thresholdObservationAmplitude (c0 ε Cε : ℝ) : ℝ :=
  Real.sqrt (c0 * ε ^ 3 / (96 * Cε))

/-- The paper's observation threshold `e(ε)`, in its displayed nested-min form. -/
noncomputable def thresholdObservationScale (c0 ε K Cε η : ℝ) : ℝ :=
  min (min (η ^ 2 / (16 * K))
      (c0 * ε ^ 3 / (16 * (1 + 6 * Cε ^ 2)))) (1 / K)

/-- Positivity and componentwise bounds for the literal threshold constants. -/
theorem thresholdObservationConstants_properties
    {δ c0 K ε : ℝ} (hδ : 0 < δ) (hc0 : 0 < c0)
    (hK : 1 ≤ K) (hε : 0 < ε) :
    let Cε := thresholdObservationDuration δ K ε
    let η := thresholdObservationAmplitude c0 ε Cε
    let e := thresholdObservationScale c0 ε K Cε η
    0 < ε * δ ∧ 0 < Cε ∧ 2 ≤ Cε ∧ K + 1 ≤ Cε ∧
      1 + Real.log (2 / (ε * δ)) ≤ Cε ∧
      0 < η ∧ η ^ 2 = c0 * ε ^ 3 / (96 * Cε) ∧
      0 < e ∧ e ≤ η ^ 2 / (16 * K) ∧
      e ≤ c0 * ε ^ 3 / (16 * (1 + 6 * Cε ^ 2)) ∧ e ≤ 1 / K := by
  dsimp only
  let Cε := max (1 + Real.log (2 / (ε * δ))) (K + 1)
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hCεK : K + 1 ≤ Cε := le_max_right _ _
  have hCεLog : 1 + Real.log (2 / (ε * δ)) ≤ Cε := le_max_left _ _
  have hCεLower : 2 ≤ Cε := by linarith
  have hCεPos : 0 < Cε := by linarith
  let η := Real.sqrt (c0 * ε ^ 3 / (96 * Cε))
  have hηArg : 0 < c0 * ε ^ 3 / (96 * Cε) := by positivity
  have hηPos : 0 < η := Real.sqrt_pos.2 hηArg
  have hηSq : η ^ 2 = c0 * ε ^ 3 / (96 * Cε) := Real.sq_sqrt hηArg.le
  let e := min (min (η ^ 2 / (16 * K))
      (c0 * ε ^ 3 / (16 * (1 + 6 * Cε ^ 2)))) (1 / K)
  have hEFirst : 0 < η ^ 2 / (16 * K) := by positivity
  have hESecond : 0 < c0 * ε ^ 3 / (16 * (1 + 6 * Cε ^ 2)) := by positivity
  have hEThird : 0 < 1 / K := by positivity
  have hEPos : 0 < e := by
    dsimp [e]
    exact lt_min (lt_min hEFirst hESecond) hEThird
  refine ⟨mul_pos hε hδ,hCεPos,hCεLower,hCεK,hCεLog,hηPos,hηSq,hEPos,?_,?_,?_⟩
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_right _ _)
  · exact min_le_right _ _

end ExtensionPrinciple.Proofs
