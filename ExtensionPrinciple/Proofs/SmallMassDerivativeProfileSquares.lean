import Mathlib.Tactic

/-! Ordinary profile-square arithmetic for the annular flux estimate,
latest TeX 1472–1489. The source-facing derivative bounds are consumed
separately; this file only integrates their scalar profile sizes. -/

namespace ExtensionPrinciple.Proofs

/-- Square the two accepted derivative-error profiles and absorb them into
a coefficient independent of the annular scale. -/
theorem smallMass_derivative_profile_squares_bound
    {Q Cin Cout M E b : ℝ} (hb : 0 < b) (hE : 0 ≤ E) :
    let er : ℝ := 16*Q*M^2/b^2+Cin*M*Real.sqrt E*b^(-(3:ℝ)/2)
    let es : ℝ := Cout*(Q*M^2/b^2+M*Real.sqrt E*b^(-(3:ℝ)/2))
    6*er^2+8*es^2 ≤
      4096*(1+Q^2)*(1+Cin^2+Cout^2)*(M^4/b^4+M^2*E/b^3) := by
  dsimp only
  let P : ℝ := Q*M^2/b^2
  let R : ℝ := M*Real.sqrt E*b^(-(3:ℝ)/2)

  have hPowerSquare : (b^(-(3:ℝ)/2))^2=b^(-(3:ℝ)) := by
    calc
      (b^(-(3:ℝ)/2))^2=b^((-(3:ℝ)/2)*2) :=
        (Real.rpow_mul_natCast hb.le (-(3:ℝ)/2) 2).symm
      _=b^(-(3:ℝ)) := by congr 1; norm_num
  have hNegativeThree : b^(-(3:ℝ))=1/b^3 := by
    calc
      b^(-(3:ℝ))=(b^(3:ℝ))⁻¹ := Real.rpow_neg hb.le (3:ℝ)
      _=1/b^3 := by
        simp only [one_div, Real.rpow_ofNat]
  have hPSquare : P^2=Q^2*M^4/b^4 := by
    dsimp [P]
    field_simp [ne_of_gt hb]
    <;> ring
  have hRSquare : R^2=M^2*E/b^3 := by
    dsimp [R]
    rw [mul_pow, mul_pow, Real.sq_sqrt hE, hPowerSquare, hNegativeThree]
    field_simp [ne_of_gt hb]
    <;> ring

  have hErrorSquare : (16*P+Cin*R)^2≤512*P^2+2*Cin^2*R^2 := by
    calc
      (16*P+Cin*R)^2≤2*(16*P)^2+2*(Cin*R)^2 := by
        nlinarith [sq_nonneg (16*P-Cin*R)]
      _=512*P^2+2*Cin^2*R^2 := by ring
  have hProfileSquare : (Cout*(P+R))^2≤2*Cout^2*P^2+2*Cout^2*R^2 := by
    have hSumSquare : (P+R)^2≤2*P^2+2*R^2 := by
      nlinarith [sq_nonneg (P-R)]
    calc
      (Cout*(P+R))^2=Cout^2*(P+R)^2 := by ring
      _≤Cout^2*(2*P^2+2*R^2) :=
        mul_le_mul_of_nonneg_left hSumSquare (sq_nonneg Cout)
      _=2*Cout^2*P^2+2*Cout^2*R^2 := by ring
  have hProfile : 6*(16*P+Cin*R)^2+8*(Cout*(P+R))^2≤
      (3072+16*Cout^2)*P^2+(12*Cin^2+16*Cout^2)*R^2 := by
    calc
      6*(16*P+Cin*R)^2+8*(Cout*(P+R))^2≤
          6*(512*P^2+2*Cin^2*R^2)+
            8*(2*Cout^2*P^2+2*Cout^2*R^2) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hErrorSquare (by norm_num))
          (mul_le_mul_of_nonneg_left hProfileSquare (by norm_num))
      _=(3072+16*Cout^2)*P^2+(12*Cin^2+16*Cout^2)*R^2 := by ring

  have hQ2Cin2 : 0≤Q^2*Cin^2 := mul_nonneg (sq_nonneg Q) (sq_nonneg Cin)
  have hQ2Cout2 : 0≤Q^2*Cout^2 := mul_nonneg (sq_nonneg Q) (sq_nonneg Cout)

  have hFirstCoeff : Q^2*(3072+16*Cout^2) ≤
      4096*(1+Q^2)*(1+Cin^2+Cout^2) := by
    nlinarith [sq_nonneg Q, sq_nonneg Cin, sq_nonneg Cout,
      hQ2Cin2, hQ2Cout2]
  have hSecondCoeff : 12*Cin^2+16*Cout^2 ≤
      4096*(1+Q^2)*(1+Cin^2+Cout^2) := by
    nlinarith [sq_nonneg Q, sq_nonneg Cin, sq_nonneg Cout,
      hQ2Cin2, hQ2Cout2]
  have hFirstFactor : 0≤M^4/b^4 := by positivity
  have hSecondFactor : 0≤M^2*E/b^3 := by positivity
  calc
    6*(16*Q*M^2/b^2+Cin*M*Real.sqrt E*b^(-(3:ℝ)/2))^2+
        8*(Cout*(Q*M^2/b^2+M*Real.sqrt E*b^(-(3:ℝ)/2)))^2 ≤
        (3072+16*Cout^2)*P^2+(12*Cin^2+16*Cout^2)*R^2 := by
      convert hProfile using 1 <;> dsimp [P,R] <;> ring
    _=(Q^2*(3072+16*Cout^2))*(M^4/b^4)+
        (12*Cin^2+16*Cout^2)*(M^2*E/b^3) := by
      rw [hPSquare, hRSquare]
      ring
    _≤4096*(1+Q^2)*(1+Cin^2+Cout^2)*(M^4/b^4)+
        4096*(1+Q^2)*(1+Cin^2+Cout^2)*(M^2*E/b^3) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right hFirstCoeff hFirstFactor)
        (mul_le_mul_of_nonneg_right hSecondCoeff hSecondFactor)
    _=4096*(1+Q^2)*(1+Cin^2+Cout^2)*
        (M^4/b^4+M^2*E/b^3) := by ring

end ExtensionPrinciple.Proofs
