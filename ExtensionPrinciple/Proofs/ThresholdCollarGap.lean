import Mathlib.Tactic

/-! Internal algebra of the threshold collar, latest TeX1047–1058.
The total-flux upper bound is the temporary contradiction branch from the
source, not a root hypothesis. -/
namespace ExtensionPrinciple.Proofs

/-- The mass range and temporary small-flux branch certify the actual collar
radius and denominator gap. No kappa<1 or epsilon<1 premise is needed. -/
theorem threshold_collar_radius_gap {κ ε c M I O L : ℝ}
    (hκ : 0 < κ) (hε : 0 < ε) (hL : 0 < L) (hc : 0 ≤ c)
    (hLower : ε ≤ 2*M/L) (hUpper : 2*M/L ≤ 1-κ)
    (_hI : 0 ≤ I) (hO : 0 ≤ O) (hcSmall : c ≤ κ/16)
    (hFlux : I+O ≤ c*ε^2*M) :
    0 < M ∧ ε < 1 ∧ κ < 1 ∧
      2*M*(1+κ/8) < L ∧
      κ/8*M ≤ 2*M*(1+κ/8)-2*(M+I) ∧
      (κ/8)/(2*(1+κ/8)) ≤ 1-2*(M+I)/(2*M*(1+κ/8)) := by
  have hLowerMul := (le_div_iff₀ hL).mp hLower
  have hUpperMul := (div_le_iff₀ hL).mp hUpper
  have hM : 0 < M := by
    have hPositive := mul_pos hε hL
    linarith only [hLowerMul,hPositive]
  have hεLt : ε < 1 := by linarith only [hLower,hUpper,hκ]
  have hκLt : κ < 1 := by
    have hRatioPos := div_pos (mul_pos (by norm_num : (0:ℝ)<2) hM) hL
    linarith only [hRatioPos,hUpper]
  have hεSq : ε^2 ≤ 1 := by nlinarith only [hε,hεLt]
  have hFluxSmall : I+O ≤ c*M := by
    calc
      I+O ≤ c*ε^2*M := hFlux
      _ ≤ c*1*M := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hεSq hc) hM.le
      _ = c*M := by ring
  have hISmall : I ≤ κ/16*M :=
    (le_add_of_nonneg_right hO).trans
      (hFluxSmall.trans (mul_le_mul_of_nonneg_right hcSmall hM.le))
  have hRadius : 0 < 2*M*(1+κ/8) := by positivity
  have hRadiusLt : 2*M*(1+κ/8) < L := by
    have hFactor : (1-κ)*(1+κ/8) < 1 := by nlinarith only [hκ,hκLt]
    have hScaled := mul_le_mul_of_nonneg_right hUpperMul (by positivity : 0 ≤ 1+κ/8)
    have hFinal := mul_lt_mul_of_pos_right hFactor hL
    nlinarith only [hScaled,hFinal]
  have hGap : κ/8*M ≤ 2*M*(1+κ/8)-2*(M+I) := by
    linarith only [hISmall]
  have hMargin := div_le_div_of_nonneg_right hGap hRadius.le
  have hRatio : (κ/8*M)/(2*M*(1+κ/8)) = (κ/8)/(2*(1+κ/8)) := by
    field_simp [ne_of_gt hM]
  have hDifference : (2*M*(1+κ/8)-2*(M+I))/(2*M*(1+κ/8)) =
      1-2*(M+I)/(2*M*(1+κ/8)) := by
    field_simp [ne_of_gt hRadius]
  rw [hRatio,hDifference] at hMargin
  exact ⟨hM,hεLt,hκLt,hRadiusLt,hGap,hMargin⟩

end ExtensionPrinciple.Proofs
