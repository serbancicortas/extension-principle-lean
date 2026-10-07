import ExtensionPrinciple.Proofs.ThresholdObservationConstants
import Mathlib.Tactic

/-! A free-real scale comparison used to pass from the source thresholds to
the logarithmic observation order, latest TeX1039–1043 and 1085–1090. -/

namespace ExtensionPrinciple.Proofs

/-- The epsilon-cubed scale is below each component of the literal observation
threshold when the order constants dominate the stated coefficients. -/
theorem thresholdObservationScale_lower_bound_core
    {ε x B D c0 K C η : ℝ}
    (hε : 0 < ε) (hεle : ε ≤ 1) (hx : 1 ≤ x)
    (hB : 0 < B) (hD : 0 < D) (hDupper : D ≤ B*x)
    (hc0 : 0 < c0) (hK : 0 < K) (hC : 0 < C)
    (hEtaSq : η^2 = c0*ε^3/(96*D))
    (hCgeK : K ≤ C)
    (hCfirst : 1536*K*B/c0 ≤ C)
    (hCsecond : 16*(1+6*B^2)/c0 ≤ C) :
    ε^3/(C*x^2) ≤ thresholdObservationScale c0 ε K D η := by
  have hxPos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hxSq : 1 ≤ x^2 := by
    simpa only [one_pow] using (sq_le_sq₀ (by norm_num) hxPos.le).2 hx
  have hxLeSq : x ≤ x^2 := by
    have hProduct := mul_nonneg hxPos.le (sub_nonneg.mpr hx)
    nlinarith only [hProduct]
  have hEpsSq : ε^2 ≤ 1 := by
    nlinarith only [hεle, mul_nonneg (sub_nonneg.mpr hεle) (by positivity : 0 ≤ 1+ε)]
  have hEpsCube : ε^3 ≤ 1 := by
    calc
      ε^3 = ε^2*ε := by ring
      _ ≤ 1*1 := mul_le_mul hEpsSq hεle hε.le (by norm_num)
      _ = 1 := by ring
  have hConstFirst : 1536*K*B ≤ c0*C := by
    calc
      1536*K*B = (1536*K*B/c0)*c0 := by field_simp [ne_of_gt hc0]
      _ ≤ C*c0 := mul_le_mul_of_nonneg_right hCfirst hc0.le
      _ = c0*C := by ring
  have hDenFirst : 1536*K*D ≤ c0*C*x^2 := by
    calc
      1536*K*D ≤ 1536*K*(B*x) :=
        mul_le_mul_of_nonneg_left hDupper (by positivity)
      _ = (1536*K*B)*x := by ring
      _ ≤ (c0*C)*x := mul_le_mul_of_nonneg_right hConstFirst hxPos.le
      _ ≤ c0*C*x^2 := by
        exact mul_le_mul_of_nonneg_left hxLeSq (mul_nonneg hc0.le hC.le)
  have hConstSecond : 16*(1+6*B^2) ≤ c0*C := by
    calc
      16*(1+6*B^2) = (16*(1+6*B^2)/c0)*c0 := by field_simp [ne_of_gt hc0]
      _ ≤ C*c0 := mul_le_mul_of_nonneg_right hCsecond hc0.le
      _ = c0*C := by ring
  have hDsquare : D^2 ≤ B^2*x^2 := by
    have h := (sq_le_sq₀ hD.le (mul_nonneg hB.le hxPos.le)).2 hDupper
    nlinarith only [h]
  have hShape : 1+6*D^2 ≤ (1+6*B^2)*x^2 := by
    calc
      1+6*D^2 ≤ 1+6*(B^2*x^2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hDsquare (by norm_num))
      _ ≤ x^2+6*B^2*x^2 := by
        calc
          1+6*(B^2*x^2) ≤ x^2+6*(B^2*x^2) := add_le_add hxSq le_rfl
          _ = x^2+6*B^2*x^2 := by ring
      _ = (1+6*B^2)*x^2 := by ring
  have hDenSecond : 16*(1+6*D^2) ≤ c0*C*x^2 := by
    calc
      16*(1+6*D^2) ≤ 16*((1+6*B^2)*x^2) :=
        mul_le_mul_of_nonneg_left hShape (by norm_num)
      _ = (16*(1+6*B^2))*x^2 := by ring
      _ ≤ (c0*C)*x^2 := mul_le_mul_of_nonneg_right hConstSecond (sq_nonneg x)
      _ = c0*C*x^2 := by ring
  have hDenLeft : 0 < C*x^2 := mul_pos hC (sq_pos_of_pos hxPos)
  have hDenFirstRight : 0 < 1536*K*D := by positivity
  have hFirst : ε^3/(C*x^2) ≤ c0*ε^3/(1536*K*D) := by
    apply (div_le_div_iff₀ hDenLeft hDenFirstRight).2
    calc
      ε^3*(1536*K*D) ≤ ε^3*(c0*C*x^2) :=
        mul_le_mul_of_nonneg_left hDenFirst (pow_nonneg hε.le 3)
      _ = c0*ε^3*(C*x^2) := by ring
  have hFirstEq : c0*ε^3/(1536*K*D) = η^2/(16*K) := by
    rw [hEtaSq]
    field_simp [ne_of_gt hK, ne_of_gt hD]
    ring
  have hDenSecondRight : 0 < 16*(1+6*D^2) := by positivity
  have hSecond : ε^3/(C*x^2) ≤ c0*ε^3/(16*(1+6*D^2)) := by
    apply (div_le_div_iff₀ hDenLeft hDenSecondRight).2
    calc
      ε^3*(16*(1+6*D^2)) ≤ ε^3*(c0*C*x^2) :=
        mul_le_mul_of_nonneg_left hDenSecond (pow_nonneg hε.le 3)
      _ = c0*ε^3*(C*x^2) := by ring
  have hDenThird : ε^3*K ≤ C*x^2 := by
    calc
      ε^3*K ≤ 1*K := mul_le_mul_of_nonneg_right hEpsCube hK.le
      _ ≤ C*x^2 := by
        simpa only [one_mul, mul_one] using
          mul_le_mul hCgeK hxSq (by norm_num) hC.le
  have hThird : ε^3/(C*x^2) ≤ 1/K := by
    apply (div_le_div_iff₀ hDenLeft hK).2
    simpa only [one_mul] using hDenThird
  change ε^3/(C*x^2) ≤ min (min (η^2/(16*K))
    (c0*ε^3/(16*(1+6*D^2)))) (1/K)
  exact le_min (le_min (hFirst.trans (by rw [hFirstEq])) hSecond) hThird

end ExtensionPrinciple.Proofs
