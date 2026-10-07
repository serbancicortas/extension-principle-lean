import Mathlib.Tactic

/-! Scalar threshold estimates for the endpoint-energy iteration, latest TeX
1802–1819. These are ordinary real inequalities; source consumers must produce
the recurrence and endpoint energy bounds from the accepted geometric/source
estimates. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Choose the permitted exterior threshold after the contraction and error
coefficients are fixed, so the two quadratic endpoint errors are small. -/
theorem exists_endpoint_energy_smallness_threshold
    {q Cwork C_H : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hWork : 0 < Cwork) (hVariation : 0 < C_H) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      Cwork*C_H^2*ε^2/(1-q) ≤ ε/64 ∧ C_H^2*ε^2 ≤ ε/16 := by
  let η : ℝ := min 1 (min ((1-q)/(64*Cwork*C_H^2)) (1/(16*C_H^2)))
  have hDen : 0 < 1-q := by linarith
  have hD1 : 0 < 64*Cwork*C_H^2 := by positivity
  have hD2 : 0 < 16*C_H^2 := by positivity
  have hη : 0 < η := by
    dsimp [η]
    positivity
  refine ⟨η,hη,?_⟩
  intro ε hε hεη
  have hη1 : η ≤ (1-q)/(64*Cwork*C_H^2) := by
    dsimp [η]
    exact (min_le_right 1 _).trans (min_le_left _ _)
  have hη2 : η ≤ 1/(16*C_H^2) := by
    dsimp [η]
    exact (min_le_right 1 _).trans (min_le_right _ _)
  have hε1 : ε ≤ (1-q)/(64*Cwork*C_H^2) :=
    (le_of_lt hεη).trans hη1
  have hε2 : ε ≤ 1/(16*C_H^2) := (le_of_lt hεη).trans hη2
  have hCoeff1 : ε*(64*Cwork*C_H^2) ≤ 1-q :=
    (le_div_iff₀ hD1).mp hε1
  have hCoeff2 : ε*(16*C_H^2) ≤ 1 := (le_div_iff₀ hD2).mp hε2
  have hFirstNumerator : Cwork*C_H^2*ε^2 ≤ (ε/64)*(1-q) := by
    have hMul := mul_le_mul_of_nonneg_left hCoeff1 (show 0 ≤ ε/64 by positivity)
    nlinarith only [hMul]
  have hFirst : Cwork*C_H^2*ε^2/(1-q) ≤ ε/64 :=
    (div_le_iff₀ hDen).2 hFirstNumerator
  have hSecond : C_H^2*ε^2 ≤ ε/16 := by
    have hMul := mul_le_mul_of_nonneg_left hCoeff2 (show 0 ≤ ε/16 by positivity)
    nlinarith only [hMul]
  exact ⟨hFirst,hSecond⟩

/-- Convert the endpoint square-root estimate into the uniform energy bound
used between consecutive full boundary-time intervals. -/
theorem endpoint_energy_from_small_sqrt_bound
    {b ε C_H E₀ E₁ : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hCH : 0 < C_H)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁)
    (hInitial : E₀ ≤ ε*b/32)
    (hSqrt : Real.sqrt E₁ ≤ Real.sqrt E₀ + Real.sqrt (b/2)*(C_H*ε))
    (hError : C_H^2*ε^2 ≤ ε/16) :
    E₁ ≤ ε*b/8 := by
  have hX : 0 ≤ Real.sqrt E₀ := Real.sqrt_nonneg E₀
  have hY : 0 ≤ Real.sqrt (b/2)*(C_H*ε) := by positivity
  have hRootBoundNonneg : 0 ≤ Real.sqrt E₀ + Real.sqrt (b/2)*(C_H*ε) :=
    add_nonneg hX hY
  have hSquare := (sq_le_sq₀ (Real.sqrt_nonneg E₁) hRootBoundNonneg).2 hSqrt
  have hXsq : (Real.sqrt E₀)^2 = E₀ := Real.sq_sqrt hE₀
  have hYsq : (Real.sqrt (b/2)*(C_H*ε))^2 = (b/2)*(C_H*ε)^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ b/2)]
  have hSumSquare :
      (Real.sqrt E₀ + Real.sqrt (b/2)*(C_H*ε))^2 ≤
        2*E₀ + 2*((b/2)*(C_H*ε)^2) := by
    have hDiff := sq_nonneg (Real.sqrt E₀-Real.sqrt (b/2)*(C_H*ε))
    nlinarith only [hDiff,hXsq,hYsq]
  have hEnergyEstimate : E₁ ≤ 2*E₀+b*C_H^2*ε^2 := by
    have hRootSq : (Real.sqrt E₁)^2 = E₁ := Real.sq_sqrt hE₁
    rw [hRootSq] at hSquare
    nlinarith only [hSquare,hSumSquare]
  have hInitialScaled : 2*E₀ ≤ ε*b/16 := by nlinarith only [hInitial]
  have hErrorScaled : b*C_H^2*ε^2 ≤ ε*b/16 := by
    have hMul := mul_le_mul_of_nonneg_left hError hb.le
    nlinarith only [hMul]
  calc
    E₁ ≤ 2*E₀+b*C_H^2*ε^2 := hEnergyEstimate
    _ ≤ ε*b/16+ε*b/16 := add_le_add hInitialScaled hErrorScaled
    _ = ε*b/8 := by ring

end ExtensionPrinciple.Proofs
