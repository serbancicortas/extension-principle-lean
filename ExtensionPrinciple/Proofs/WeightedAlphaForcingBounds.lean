import ExtensionPrinciple.Internal.ScalarBounds
import ExtensionPrinciple.Proofs.RadialCalculus

/-! P06 forcing estimate, sole latest TeX745–759.
The conditional helper consumes the already-proved P03/P05 outputs. These
outputs must be supplied internally by the exact P06 provider. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The lapse-weighted forcing is bounded by one uniform constant times
(-nu)/r^2; all denominator and sign facts come from the actual source geometry. -/
theorem source_lapseWeightedAlpha_forcing_bound {ui ℓ Λ κ C : ℝ}
    {F : NullFields} (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hC : 0 ≤ C)
    (hScalar : ∀ q ∈ (originalTriangle ui).points, |scalarRatio F q.1 q.2| ≤ C)
    {p : Point} (hp : p ∈ (originalTriangle ui).offAxis) :
    |(F.lambda p.1 p.2)^2 * (-F.nu p.1 p.2) /
      ((1-mu F p.1 p.2)*(F.r p.1 p.2)^2) * scalarRatio F p.1 p.2 *
        ((scalarRatio F p.1 p.2)^2-3*mu F p.1 p.2)| ≤
      ((Λ^2/κ)*C*(C^2+3)) * ((-F.nu p.1 p.2)/(F.r p.1 p.2)^2) := by
  have hSigns := hSource.2.2.1 p hp.1
  have hBounds := hGeometry.2.2.2.1 p hp.1
  have hκ : 0 < κ := hGeometry.2.2.1
  have hOne : 0 < 1-mu F p.1 p.2 := sub_pos.mpr hSigns.2.2.2
  have hRadius := hSource.2.1.2.2.2.2 p hp
  have hT := hScalar p hp.1
  have hTSq : (scalarRatio F p.1 p.2)^2 ≤ C^2 := by
    apply sq_le_sq.mpr
    simpa only [abs_of_nonneg hC] using hT
  have hLambdaSq : (F.lambda p.1 p.2)^2 ≤ Λ^2 :=
    pow_le_pow_left₀ hSigns.1.le hBounds.2.1 2
  have hPolynomial : |(scalarRatio F p.1 p.2)^2-3*mu F p.1 p.2| ≤ C^2+3 := by
    have hTriangle : |(scalarRatio F p.1 p.2)^2-3*mu F p.1 p.2| ≤
        |(scalarRatio F p.1 p.2)^2| + |3*mu F p.1 p.2| := by
      simpa only [sub_zero,zero_sub,abs_neg] using
        abs_sub_le ((scalarRatio F p.1 p.2)^2) 0 (3*mu F p.1 p.2)
    rw [abs_of_nonneg (sq_nonneg (scalarRatio F p.1 p.2)),
      abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hSigns.2.2.1)] at hTriangle
    linarith only [hTriangle,hTSq,hSigns.2.2.2]
  have hRatio : (F.lambda p.1 p.2)^2/(1-mu F p.1 p.2) ≤ Λ^2/κ := by
    apply (div_le_iff₀ hOne).mpr
    have hLower := mul_le_mul_of_nonneg_left hBounds.2.2.1
      (div_nonneg (sq_nonneg Λ) hκ.le)
    rw [div_mul_cancel₀ _ hκ.ne'] at hLower
    exact hLambdaSq.trans hLower
  have hGain := mul_le_mul hRatio hT (abs_nonneg _) (div_nonneg (sq_nonneg Λ) hκ.le)
  have hGainFull := mul_le_mul hGain hPolynomial (abs_nonneg _)
    (mul_nonneg (div_nonneg (sq_nonneg Λ) hκ.le) hC)
  have hRate : 0 ≤ (-F.nu p.1 p.2)/(F.r p.1 p.2)^2 :=
    div_nonneg (neg_pos.mpr hSigns.2.1).le (sq_nonneg _)
  have hFinal := mul_le_mul_of_nonneg_right hGainFull hRate
  have hEq :
      |(F.lambda p.1 p.2)^2 * (-F.nu p.1 p.2) /
        ((1-mu F p.1 p.2)*(F.r p.1 p.2)^2) * scalarRatio F p.1 p.2 *
          ((scalarRatio F p.1 p.2)^2-3*mu F p.1 p.2)| =
      ((F.lambda p.1 p.2)^2/(1-mu F p.1 p.2) * |scalarRatio F p.1 p.2| *
        |(scalarRatio F p.1 p.2)^2-3*mu F p.1 p.2|) *
          ((-F.nu p.1 p.2)/(F.r p.1 p.2)^2) := by
    rw [abs_mul,abs_mul,abs_div,abs_mul,abs_mul]
    rw [abs_of_nonneg (sq_nonneg (F.lambda p.1 p.2)),
      abs_of_nonneg (neg_pos.mpr hSigns.2.1).le,
      abs_of_pos hOne,abs_of_nonneg (sq_nonneg (F.r p.1 p.2))]
    field_simp [ne_of_gt hOne,ne_of_gt hRadius]
  rw [hEq]
  exact hFinal

end ExtensionPrinciple.Proofs
