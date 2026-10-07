import ExtensionPrinciple.Internal.RadialInterpolation

/-! Exterior-region forcing bound, latest TeX 1759–1763.
The pointwise scalar and cubic estimates are consumed as already-produced
P05/P06 conclusions; neither is added as a source premise. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The lapse-weighted forcing is bounded by a constant times
`mu * (-nu) / r^2`. The cubic scalar estimate is essential here; a quadratic
bound on the scalar ratio is not assumed. -/
theorem source_smallExterior_lapseWeightedAlpha_forcing_bound
    {ui ℓ Λ κ : ℝ} {F : NullFields}
    (hData : Internal.OriginalData ui F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hScalar : Internal.ScalarConclusion ui F)
    (hInterpolation : Internal.RadialInterpolationConclusion ui F) :
    ∃ D : ℝ, 0 < D ∧ ∀ p ∈ (originalTriangle ui).offAxis,
      |(F.lambda p.1 p.2)^2 * (-F.nu p.1 p.2) /
        ((1 - mu F p.1 p.2) * (F.r p.1 p.2)^2) *
          scalarRatio F p.1 p.2 *
            ((scalarRatio F p.1 p.2)^2 - 3 * mu F p.1 p.2)| ≤
        D * mu F p.1 p.2 * ((-F.nu p.1 p.2) / (F.r p.1 p.2)^2) := by
  obtain ⟨C, hCpos, hCuniform⟩ := hScalar
  obtain ⟨Cubic, hCubicPos, hInterpolationUniform⟩ := hInterpolation
  have hΛpos := hGeometry.2.1
  have hκpos := hGeometry.2.2.1
  let D := (Λ ^ 2 / κ) * (Cubic + 3 * C)
  have hDpos : 0 < D := by
    dsimp [D]
    positivity
  refine ⟨D, hDpos, ?_⟩
  intro p hp
  have hPoints : p ∈ (originalTriangle ui).points := hp.1
  have hSource := hData.2.1
  have hSigns := hSource.2.2.1 p hPoints
  have hBounds := hGeometry.2.2.2.1 p hPoints
  have hRadius := hSource.2.1.2.2.2.2 p hp
  have hOne : 0 < 1 - mu F p.1 p.2 := sub_pos.mpr hSigns.2.2.2
  have hMu : 0 ≤ mu F p.1 p.2 := hSigns.2.2.1
  have hTBound : |scalarRatio F p.1 p.2| ≤ C := by
    have h := hCuniform p hPoints
    linarith only [h, abs_nonneg (alphaRatio F p.1 p.2),
      abs_nonneg (F.phi p.1 p.2)]
  have hCubic := (hInterpolationUniform p hPoints).2
  have hPolynomial :
      |scalarRatio F p.1 p.2| *
        |(scalarRatio F p.1 p.2)^2 - 3 * mu F p.1 p.2| ≤
          (Cubic + 3 * C) * mu F p.1 p.2 := by
    have hTriangle :
        |(scalarRatio F p.1 p.2)^2 - 3 * mu F p.1 p.2| ≤
          (scalarRatio F p.1 p.2)^2 + 3 * mu F p.1 p.2 := by
      have h := abs_sub_le ((scalarRatio F p.1 p.2)^2) 0
        (3 * mu F p.1 p.2)
      rw [sub_zero, zero_sub, abs_neg,
        abs_of_nonneg (sq_nonneg (scalarRatio F p.1 p.2)),
        abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hMu)] at h
      exact h
    calc
      _ ≤ |scalarRatio F p.1 p.2| *
          ((scalarRatio F p.1 p.2)^2 + 3 * mu F p.1 p.2) :=
            mul_le_mul_of_nonneg_left hTriangle (abs_nonneg _)
      _ = |scalarRatio F p.1 p.2| ^ 3 +
          3 * |scalarRatio F p.1 p.2| * mu F p.1 p.2 := by
            rw [← sq_abs]
            ring
      _ ≤ Cubic * mu F p.1 p.2 +
          3 * C * mu F p.1 p.2 := by
            apply add_le_add hCubic
            calc
              3 * |scalarRatio F p.1 p.2| * mu F p.1 p.2 =
                  (3 * |scalarRatio F p.1 p.2|) * mu F p.1 p.2 := by ring
              _ ≤ (3 * C) * mu F p.1 p.2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hTBound (by norm_num)) hMu
              _ = 3 * C * mu F p.1 p.2 := by ring
      _ = (Cubic + 3 * C) * mu F p.1 p.2 := by ring
  have hLambdaSq : (F.lambda p.1 p.2)^2 ≤ Λ ^ 2 :=
    pow_le_pow_left₀ hSigns.1.le hBounds.2.1 2
  have hRatio :
      (F.lambda p.1 p.2)^2 / (1 - mu F p.1 p.2) ≤ Λ ^ 2 / κ := by
    apply (div_le_iff₀ hOne).mpr
    have hLower := mul_le_mul_of_nonneg_left hBounds.2.2.1
      (div_nonneg (sq_nonneg Λ) hκpos.le)
    rw [div_mul_cancel₀ _ hκpos.ne'] at hLower
    exact hLambdaSq.trans hLower
  have hCoefficientNonneg : 0 ≤ (Cubic + 3 * C) * mu F p.1 p.2 :=
    mul_nonneg (add_nonneg hCubicPos.le (mul_nonneg (by norm_num) hCpos.le)) hMu
  have hRatioNonneg : 0 ≤ (F.lambda p.1 p.2)^2 / (1 - mu F p.1 p.2) :=
    div_nonneg (sq_nonneg _) hOne.le
  have hWeighted :
      (F.lambda p.1 p.2)^2 / (1 - mu F p.1 p.2) *
          (|scalarRatio F p.1 p.2| *
            |(scalarRatio F p.1 p.2)^2 - 3 * mu F p.1 p.2|) ≤
        (Λ ^ 2 / κ) * ((Cubic + 3 * C) * mu F p.1 p.2) := by
    calc
      _ ≤ (Λ ^ 2 / κ) *
          (|scalarRatio F p.1 p.2| *
            |(scalarRatio F p.1 p.2)^2 - 3 * mu F p.1 p.2|) :=
          mul_le_mul_of_nonneg_right hRatio (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ (Λ ^ 2 / κ) * ((Cubic + 3 * C) * mu F p.1 p.2) :=
          mul_le_mul_of_nonneg_left hPolynomial
            (div_nonneg (sq_nonneg Λ) hκpos.le)
  have hRate : 0 ≤ (-F.nu p.1 p.2) / (F.r p.1 p.2)^2 :=
    div_nonneg (neg_pos.mpr hSigns.2.1).le (sq_nonneg _)
  have hFinal := mul_le_mul_of_nonneg_right hWeighted hRate
  have hEq :
      |(F.lambda p.1 p.2)^2 * (-F.nu p.1 p.2) /
        ((1 - mu F p.1 p.2) * (F.r p.1 p.2)^2) *
          scalarRatio F p.1 p.2 *
            ((scalarRatio F p.1 p.2)^2 - 3 * mu F p.1 p.2)| =
      ((F.lambda p.1 p.2)^2 / (1 - mu F p.1 p.2) *
        |scalarRatio F p.1 p.2| *
        |(scalarRatio F p.1 p.2)^2 - 3 * mu F p.1 p.2|) *
        ((-F.nu p.1 p.2) / (F.r p.1 p.2)^2) := by
    rw [abs_mul, abs_mul, abs_div, abs_mul, abs_mul]
    rw [abs_of_nonneg (sq_nonneg (F.lambda p.1 p.2)),
      abs_of_nonneg (neg_pos.mpr hSigns.2.1).le,
      abs_of_pos hOne, abs_of_nonneg (sq_nonneg (F.r p.1 p.2))]
    field_simp [ne_of_gt hOne, ne_of_gt hRadius]
  rw [hEq]
  simpa [D, mul_assoc, mul_left_comm, mul_comm] using hFinal

end ExtensionPrinciple.Proofs
