import Mathlib.Tactic

/-! Numerical core for the stopping-radius contradiction, latest TeX1118 and
1143–1148. The variables below are ordinary real scalars; the source-facing
argument must derive the energy, mass, and amplitude inequalities separately. -/

namespace ExtensionPrinciple.Proofs

/-- The stopping fraction selected in the threshold argument. -/
noncomputable def thresholdStoppingRatio (κ η : ℝ) : ℝ :=
  κ * η ^ 2 / (64 + κ * η ^ 2)

theorem thresholdStoppingRatio_bounds {κ η : ℝ}
    (hκ : 0 < κ) (hη : 0 < η) :
    0 < thresholdStoppingRatio κ η ∧ thresholdStoppingRatio κ η < 1 := by
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  have hNumerator : 0 < κ * η ^ 2 := mul_pos hκ hη2
  have hDenominator : 0 < 64 + κ * η ^ 2 := by positivity
  constructor
  · exact div_pos hNumerator hDenominator
  · apply (div_lt_one hDenominator).2
    nlinarith

private theorem reciprocal_product_difference {r L : ℝ} (hr : r ≠ 0) (hL : L ≠ 0) :
    1/(r*L)-1/L = (1-r)/(r*L) := by
  field_simp [hr,hL]

/-- The scalar mass lower bound contradicts the untrapped inequality after
the prescribed stopping-radius choice. -/
theorem threshold_large_scalar_mass_contradiction
    {κ η L q K E M : ℝ}
    (hκ : 0 < κ) (hη : 0 < η) (hL : 0 < L)
    (hq : η * L / 2 ≤ q)
    (hEnergy : K * E ≤ L)
    (hMass :
      κ * q ^ 2 / 4 *
          (1 / (thresholdStoppingRatio κ η * L) - 1 / L) - K / 2 * E ≤ M)
    (hUntrapped : 2 * M < L) : False := by
  let ρ := thresholdStoppingRatio κ η
  have hρ := thresholdStoppingRatio_bounds hκ hη
  have hDifferenceEq :
      1 / (ρ * L) - 1 / L = (1 - ρ) / (ρ * L) := by
    exact reciprocal_product_difference (ne_of_gt hρ.1) (ne_of_gt hL)
  have hDifference : 0 < 1 / (ρ * L) - 1 / L := by
    rw [hDifferenceEq]
    exact div_pos (sub_pos.mpr hρ.2) (mul_pos hρ.1 hL)
  have hAmplitudeNonneg : 0 ≤ η * L / 2 := by positivity
  have hQNonneg : 0 ≤ q := le_trans hAmplitudeNonneg hq
  have hAmplitudeSq : (η * L / 2) ^ 2 ≤ q ^ 2 :=
    (sq_le_sq₀ hAmplitudeNonneg hQNonneg).2 hq
  have hExactCoefficient :
      (κ / 4) * (η * L / 2) ^ 2 *
          (1 / (ρ * L) - 1 / L) = 4 * L := by
    dsimp [ρ, thresholdStoppingRatio]
    field_simp [ne_of_gt hκ, ne_of_gt hη, ne_of_gt hL,
      ne_of_gt (mul_pos hκ (sq_pos_of_pos hη))]
    ring
  have hSquareScale : (κ / 4) * (η * L / 2) ^ 2 ≤ (κ / 4) * q ^ 2 :=
    mul_le_mul_of_nonneg_left hAmplitudeSq (by positivity)
  have hMain :
      4 * L ≤ κ * q ^ 2 / 4 * (1 / (ρ * L) - 1 / L) := by
    calc
      4 * L = (κ / 4) * (η * L / 2) ^ 2 *
          (1 / (ρ * L) - 1 / L) := hExactCoefficient.symm
      _ ≤ (κ / 4) * q ^ 2 * (1 / (ρ * L) - 1 / L) :=
        mul_le_mul_of_nonneg_right hSquareScale hDifference.le
      _ = κ * q ^ 2 / 4 * (1 / (ρ * L) - 1 / L) := by ring
  have hMassLower : 7 * L / 2 ≤ M := by
    have hMassLower' : 4 * L - K / 2 * E ≤ M := by
      linarith only [hMain, hMass]
    nlinarith only [hMassLower', hEnergy]
  exact (not_lt_of_ge hMassLower) (by nlinarith only [hUntrapped, hL])

end ExtensionPrinciple.Proofs
