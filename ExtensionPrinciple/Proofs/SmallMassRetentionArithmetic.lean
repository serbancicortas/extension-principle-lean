import Mathlib.Tactic

/-! Ordinary scalar arithmetic for the retained-mass step, latest TeX
1444–1454. The two outer-mass estimates are conditional inputs here; their
source-facing producers are proved separately. Parameters are selected in
the order ell, epsilon0, delta, before the source mass and cylinder size. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Combine the late lower mass estimate and outer increment estimate without
altering either source-facing estimate. -/
theorem smallMass_retention_from_outer_bounds
    {κ K Q Cθ A m₀ L E mL mb ell ε₀ δ : ℝ}
    (hκ : 0 < κ) (hK : 1 ≤ K) (hQ : 0 < Q) (hCθ : 0 < Cθ)
    (hA : 0 < A) (hm₀ : 0 < m₀) (hL : 0 < L)
    (hell : 64 ≤ ell) (hε₀ : 0 < ε₀) (hδ₀ : 0 ≤ δ)
    (hEllEpsilon : ell*A*ε₀ ≤ 1)
    (hEpsilonCharge : Q^2*A^2*ε₀ ≤ 1/4)
    (hChargeSmall : 648*Q^2*A/ell ≤ κ/4)
    (hDeltaSmall : δ*(κ*(1+K)+4+8*K^2+Cθ^2/ell^2) ≤ κ/4)
    (hSmallMassRatio : m₀/L ≤ ε₀)
    (hE : 0 ≤ E) (hObservationSmall : E ≤ δ*m₀)
    (hLateLower : κ*(m₀-(1+K)*E-Q^2*(A*m₀)^2/L) ≤ mL)
    (hOuterIncrement : mL-mb ≤
      648*Q^2*(A*m₀)^2/(ell*(A*m₀)) + (4+8*K^2)*E +
        Cθ^2*(A*m₀)^2*E/(ell*(A*m₀))^2) :
    64*(A*m₀) ≤ L ∧ κ*m₀/4 ≤ mb := by
  have hellPos : 0 < ell := lt_of_lt_of_le (by norm_num) hell
  have hMassPos : 0 < A*m₀ := mul_pos hA hm₀
  have hRadialSize : ell*A*m₀ ≤ L := by
    have hSmallProduct : ell*A*(m₀/L) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hSmallMassRatio
        (mul_nonneg (by positivity : 0 ≤ ell) hA.le)).trans hEllEpsilon
    have hIdentity : ell*A*(m₀/L) = (ell*A*m₀)/L := by
      field_simp [ne_of_gt hL]
    rw [hIdentity] at hSmallProduct
    simpa only [one_mul] using (div_le_iff₀ hL).1 hSmallProduct
  have hSize : 64*(A*m₀) ≤ L := by
    calc
      64*(A*m₀) ≤ ell*(A*m₀) := mul_le_mul_of_nonneg_right hell hMassPos.le
      _ ≤ L := by simpa only [mul_assoc] using hRadialSize

  have hLateError :
      (κ*Q^2*(A*m₀)^2/L ≤ (κ/4)*m₀) := by
    have hCoeff : Q^2*A^2*(m₀/L) ≤ 1/4 := by
      calc
        Q^2*A^2*(m₀/L) ≤ Q^2*A^2*ε₀ :=
          mul_le_mul_of_nonneg_left hSmallMassRatio (by positivity)
        _ ≤ 1/4 := hEpsilonCharge
    have hIdentity : κ*Q^2*(A*m₀)^2/L =
        (κ*(Q^2*A^2*(m₀/L)))*m₀ := by
      field_simp [ne_of_gt hL] <;> ring
    rw [hIdentity]
    have hCoeff' : κ*(Q^2*A^2*(m₀/L)) ≤ κ/4 := by
      calc
        κ*(Q^2*A^2*(m₀/L)) ≤ κ*(1/4) :=
          mul_le_mul_of_nonneg_left hCoeff hκ.le
        _ = κ/4 := by ring
    exact mul_le_mul_of_nonneg_right hCoeff' hm₀.le

  have hChargeError :
      (648*Q^2*(A*m₀)^2/(ell*(A*m₀)) ≤ (κ/4)*m₀) := by
    have hIdentity : 648*Q^2*(A*m₀)^2/(ell*(A*m₀)) =
        (648*Q^2*A/ell)*m₀ := by
      field_simp [ne_of_gt hellPos, ne_of_gt hA, ne_of_gt hm₀] <;> ring
    rw [hIdentity]
    exact mul_le_mul_of_nonneg_right hChargeSmall hm₀.le

  have hRemainderError :
      Cθ^2*(A*m₀)^2*E/(ell*(A*m₀))^2 = Cθ^2/ell^2*E := by
    field_simp [ne_of_gt hellPos, ne_of_gt hA, ne_of_gt hm₀]
  have hLinearCoeff :
      0 ≤ κ*(1+K)+(4+8*K^2)+Cθ^2/ell^2 := by positivity
  have hLinearError :
      (κ*(1+K)+(4+8*K^2)+Cθ^2/ell^2)*E ≤ (κ/4)*m₀ := by
    have hDeltaSmall' :
        δ*(κ*(1+K)+(4+8*K^2)+Cθ^2/ell^2) ≤ κ/4 := by
      simpa only [add_assoc] using hDeltaSmall
    calc
      (κ*(1+K)+(4+8*K^2)+Cθ^2/ell^2)*E ≤
          (κ*(1+K)+(4+8*K^2)+Cθ^2/ell^2)*(δ*m₀) :=
        mul_le_mul_of_nonneg_left hObservationSmall hLinearCoeff
      _ = (δ*(κ*(1+K)+(4+8*K^2)+Cθ^2/ell^2))*m₀ := by ring
      _ ≤ (κ/4)*m₀ := mul_le_mul_of_nonneg_right hDeltaSmall' hm₀.le

  have hTotalError :
      (κ*(1+K)*E+κ*Q^2*(A*m₀)^2/L+
        648*Q^2*(A*m₀)^2/(ell*(A*m₀))+(4+8*K^2)*E+
        Cθ^2*(A*m₀)^2*E/(ell*(A*m₀))^2 ≤ (3*κ/4)*m₀) := by
    rw [hRemainderError]
    calc
      κ*(1+K)*E+κ*Q^2*(A*m₀)^2/L+
          648*Q^2*(A*m₀)^2/(ell*(A*m₀))+(4+8*K^2)*E+Cθ^2/ell^2*E
          ≤ (κ/4)*m₀+(κ/4)*m₀+(κ/4)*m₀ := by
        nlinarith only [hLateError,hChargeError,hLinearError]
      _ = (3*κ/4)*m₀ := by ring

  have hLowerExpanded :
      κ*m₀-(κ*(1+K)*E+κ*Q^2*(A*m₀)^2/L) ≤ mL := by
    calc
      κ*m₀-(κ*(1+K)*E+κ*Q^2*(A*m₀)^2/L) =
          κ*(m₀-(1+K)*E-Q^2*(A*m₀)^2/L) := by ring
      _ ≤ mL := hLateLower
  have hCombined :
      (κ*m₀-(κ*(1+K)*E+κ*Q^2*(A*m₀)^2/L+
        648*Q^2*(A*m₀)^2/(ell*(A*m₀))+(4+8*K^2)*E+
        Cθ^2*(A*m₀)^2*E/(ell*(A*m₀))^2) ≤ mb) := by
    linarith only [hLowerExpanded,hOuterIncrement]
  exact ⟨hSize, by
    have hQuarter : κ*m₀-(3*κ/4)*m₀ = κ*m₀/4 := by ring
    nlinarith only [hCombined,hTotalError,hQuarter]⟩

/-- A concrete source-independent choice of the scalar smallness parameters.
The order of choice is `ell`, then `epsilon0`, then `delta`; all depend only
on the fixed coefficients `κ`, `K`, `Q`, `Cθ`, and `A`. -/
theorem smallMass_retention_parameters
    {κ K Q Cθ A : ℝ}
    (hκ : 0 < κ) (hK : 1 ≤ K) (hQ : 0 < Q)
    (hCθ : 0 < Cθ) (hA : 0 < A) :
    ∃ ell ε₀ δ : ℝ,
      64 ≤ ell ∧ 0 < ε₀ ∧ 0 < δ ∧
      ell*A*ε₀ ≤ 1 ∧ Q^2*A^2*ε₀ ≤ 1/4 ∧
      648*Q^2*A/ell ≤ κ/4 ∧ δ ≤ 1/(16*K) ∧
      δ*(κ*(1+K)+4+8*K^2+Cθ^2/ell^2) ≤ κ/4 := by
  have hKPos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let ell : ℝ := 64+2592*Q^2*A/κ
  have hellPos : 0 < ell := by dsimp [ell]; positivity
  have hell : 64 ≤ ell := by
    dsimp [ell]
    exact le_add_of_nonneg_right (by positivity)
  have hEllCharge : 648*Q^2*A/ell ≤ κ/4 := by
    have hLarge : 2592*Q^2*A/κ ≤ ell := by
      dsimp [ell]
      exact le_add_of_nonneg_left (by norm_num)
    have hScaled : 2592*Q^2*A ≤ κ*ell := by
      simpa only [mul_comm] using (div_le_iff₀ hκ).1 hLarge
    apply (div_le_iff₀ hellPos).2
    nlinarith only [hScaled]

  let ε₀ : ℝ := min (1/(4*Q^2*A^2)) (1/(2*ell*A))
  have hε₀Pos : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min (by positivity) (by positivity)
  have hEpsilonCharge : Q^2*A^2*ε₀ ≤ 1/4 := by
    have hMin : ε₀ ≤ 1/(4*Q^2*A^2) := min_le_left _ _
    calc
      Q^2*A^2*ε₀ ≤ Q^2*A^2*(1/(4*Q^2*A^2)) :=
        mul_le_mul_of_nonneg_left hMin (by positivity)
      _ = 1/4 := by field_simp [ne_of_gt hQ, ne_of_gt hA] <;> ring
  have hEllEpsilon : ell*A*ε₀ ≤ 1 := by
    have hMin : ε₀ ≤ 1/(2*ell*A) := min_le_right _ _
    calc
      ell*A*ε₀ ≤ ell*A*(1/(2*ell*A)) :=
        mul_le_mul_of_nonneg_left hMin (mul_nonneg hellPos.le hA.le)
      _ = 1/2 := by field_simp [ne_of_gt hellPos, ne_of_gt hA] <;> ring
      _ ≤ 1 := by norm_num

  let D : ℝ := κ*(1+K)+4+8*K^2+Cθ^2/ell^2
  have hD : 0 < D := by dsimp [D]; positivity
  let δ : ℝ := min (1/(16*K)) ((κ/4)/D)
  have hδPos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by positivity)
      (div_pos (by positivity) hD)
  have hδK : δ ≤ 1/(16*K) := min_le_left _ _
  have hDeltaSmall :
      δ*(κ*(1+K)+4+8*K^2+Cθ^2/ell^2) ≤ κ/4 := by
    have hMin : δ ≤ (κ/4)/D := min_le_right _ _
    have hProduct : δ*D ≤ κ/4 := (le_div_iff₀ hD).1 hMin
    simpa only [D, add_assoc] using hProduct

  exact ⟨ell,ε₀,δ,hell,hε₀Pos,hδPos,hEllEpsilon,hEpsilonCharge,
    hEllCharge,hδK,hDeltaSmall⟩

end ExtensionPrinciple.Proofs
