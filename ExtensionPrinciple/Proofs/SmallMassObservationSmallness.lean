import Mathlib.Tactic

/-! Ordinary positive-parameter choice for the final small-observation
argument, latest TeX 1515–1535. -/

namespace ExtensionPrinciple.Proofs

/-- Choose epsilon and delta to meet the geometric and observation budgets. -/
theorem exists_small_mass_observation_smallness
    {A H ell q epsilonBase deltaBase χ : ℝ}
    (hA : 0 < A) (hH : 0 < H) (hEll : 0 < ell) (hq : 0 < q)
    (hEpsilonBase : 0 < epsilonBase) (hDeltaBase : 0 < deltaBase)
    (hχ : 0 ≤ χ) :
    ∃ epsilon delta : ℝ,
      0 < epsilon ∧ 0 < delta ∧ epsilon ≤ epsilonBase ∧
      delta ≤ deltaBase ∧ ell * A * epsilon ≤ 1/2 ∧
      H * ell * A * epsilon ≤ 1 ∧
      ((28 + χ * H / ell^2) * delta) / A < q / 4 := by
  let coefficient : ℝ := 28 + χ * H / ell^2
  have hCoefficient : 0 < coefficient := by
    dsimp [coefficient]
    have hNoise : 0 ≤ χ * H / ell^2 :=
      div_nonneg (mul_nonneg hχ hH.le) (sq_nonneg ell)
    linarith
  let epsilonHalf : ℝ := (1/2) / (ell * A)
  let epsilonDuration : ℝ := 1 / (H * (ell * A))
  let epsilon : ℝ := min epsilonBase (min epsilonHalf epsilonDuration)
  let deltaSmall : ℝ := (A * q) / (8 * coefficient)
  let delta : ℝ := min (deltaBase / 2) deltaSmall
  have hEpsilonHalf : 0 < epsilonHalf := by
    dsimp [epsilonHalf]
    positivity
  have hEpsilonDuration : 0 < epsilonDuration := by
    dsimp [epsilonDuration]
    positivity
  have hEpsilon : 0 < epsilon := by
    dsimp [epsilon]
    exact lt_min hEpsilonBase (lt_min hEpsilonHalf hEpsilonDuration)
  have hEpsilonLeBase : epsilon ≤ epsilonBase := by
    dsimp [epsilon]
    exact min_le_left _ _
  have hEpsilonLeHalf : epsilon ≤ epsilonHalf := by
    dsimp [epsilon]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hEpsilonLeDuration : epsilon ≤ epsilonDuration := by
    dsimp [epsilon]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hEpsilonGeometry : ell * A * epsilon ≤ 1/2 := by
    have hProduct := (le_div_iff₀ (mul_pos hEll hA)).mp (by
      change epsilon ≤ (1/2) / (ell * A) at hEpsilonLeHalf
      exact hEpsilonLeHalf)
    calc
      ell * A * epsilon = epsilon * (ell * A) := by ring
      _ ≤ 1/2 := hProduct
  have hEpsilonDurationBound : H * ell * A * epsilon ≤ 1 := by
    have hProduct := (le_div_iff₀ (mul_pos hH (mul_pos hEll hA))).mp (by
      change epsilon ≤ 1 / (H * (ell * A)) at hEpsilonLeDuration
      exact hEpsilonLeDuration)
    calc
      H * ell * A * epsilon = epsilon * (H * (ell * A)) := by ring
      _ ≤ 1 := hProduct
  have hDeltaSmall : 0 < deltaSmall := by
    dsimp [deltaSmall]
    positivity
  have hDelta : 0 < delta := by
    dsimp [delta]
    exact lt_min (by positivity) hDeltaSmall
  have hDeltaLeBase : delta ≤ deltaBase := by
    calc
      delta ≤ deltaBase / 2 := min_le_left _ _
      _ ≤ deltaBase := by linarith
  have hDeltaLeSmall : delta ≤ deltaSmall := by
    dsimp [delta]
    exact min_le_right _ _
  have hDeltaRatio : coefficient * delta / A ≤ q / 8 := by
    apply (div_le_iff₀ hA).2
    calc
      coefficient * delta ≤ coefficient * deltaSmall :=
        mul_le_mul_of_nonneg_left hDeltaLeSmall hCoefficient.le
      _ = (q / 8) * A := by
        dsimp [deltaSmall]
        field_simp [ne_of_gt hCoefficient]
        <;> ring
  have hDeltaStrict : coefficient * delta / A < q / 4 := by
    calc
      coefficient * delta / A ≤ q / 8 := hDeltaRatio
      _ < q / 4 := by linarith
  refine ⟨epsilon, delta, hEpsilon, hDelta, hEpsilonLeBase,
    hDeltaLeBase, hEpsilonGeometry, hEpsilonDurationBound, ?_⟩
  simpa only [coefficient] using hDeltaStrict

end ExtensionPrinciple.Proofs
