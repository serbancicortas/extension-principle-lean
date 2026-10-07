import Mathlib.Tactic

/-! Ordinary real algebra for the two-lapse flux identity, latest TeX
1455–1489. The source-facing theorem supplies the pointwise errors and the
exact flux identity separately. -/

namespace ExtensionPrinciple.Proofs

/-- Control the exact two-lapse quadratic density by its scalar profile and
the two absolute errors. -/
theorem weighted_scalar_flux_error_bound
    {rho x y B Y er es : ℝ}
    (hRhoLower : 1/2 ≤ rho) (hRhoUpper : rho ≤ 1)
    (hEr : 0 ≤ er) (hEs : 0 ≤ es)
    (hXError : |x-B| ≤ er) (hYError : |y-Y| ≤ es) :
    rho*x^2+(y+rho*x)^2/rho ≤
      6*rho*B^2+8*Y^2+6*er^2+8*es^2 := by
  have hRhoPos : 0 < rho := by linarith
  have hCoreSquare : (y+rho*x)^2 ≤ 2*y^2+2*(rho*x)^2 := by
    nlinarith [sq_nonneg (y-rho*x)]
  have hCore : rho*x^2+(y+rho*x)^2/rho ≤ 3*rho*x^2+4*y^2 := by
    calc
      rho*x^2+(y+rho*x)^2/rho ≤
          rho*x^2+(2*y^2+2*(rho*x)^2)/rho :=
        add_le_add le_rfl
          (div_le_div_of_nonneg_right hCoreSquare hRhoPos.le)
      _ = 3*rho*x^2+2*y^2/rho := by
        field_simp [ne_of_gt hRhoPos] <;> ring
      _ ≤ 3*rho*x^2+4*y^2 := by
        have hYNum : 2*y^2 ≤ 4*y^2*rho := by
          calc
            2*y^2 = 4*y^2*(1/2) := by ring
            _ ≤ 4*y^2*rho :=
              mul_le_mul_of_nonneg_left hRhoLower (by positivity : 0 ≤ 4*y^2)
        have hYDen : 2*y^2/rho ≤ 4*y^2 :=
          (div_le_iff₀ hRhoPos).2 hYNum
        exact add_le_add le_rfl hYDen

  have hXAbsSquare : |x-B|^2 ≤ er^2 := by
    have hProduct := mul_nonneg (sub_nonneg.mpr hXError)
      (add_nonneg hEr (abs_nonneg (x-B)))
    nlinarith only [hProduct, sq_abs (x-B)]
  have hYAbsSquare : |y-Y|^2 ≤ es^2 := by
    have hProduct := mul_nonneg (sub_nonneg.mpr hYError)
      (add_nonneg hEs (abs_nonneg (y-Y)))
    nlinarith only [hProduct, sq_abs (y-Y)]
  have hXSquare : x^2 ≤ 2*B^2+2*er^2 := by
    nlinarith [sq_nonneg (B-(x-B)), sq_abs (x-B), hXAbsSquare]
  have hYSquare : y^2 ≤ 2*Y^2+2*es^2 := by
    nlinarith [sq_nonneg (Y-(y-Y)), sq_abs (y-Y), hYAbsSquare]
  have hRhoErSquare : rho*er^2 ≤ er^2 := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hRhoUpper (sq_nonneg er))
  calc
    rho*x^2+(y+rho*x)^2/rho ≤ 3*rho*x^2+4*y^2 := hCore
    _ ≤ 3*rho*(2*B^2+2*er^2)+4*(2*Y^2+2*es^2) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hXSquare (by positivity)
      · exact mul_le_mul_of_nonneg_left hYSquare (by norm_num)
    _ = 6*rho*B^2+6*rho*er^2+8*Y^2+8*es^2 := by ring
    _ ≤ 6*rho*B^2+6*er^2+8*Y^2+8*es^2 := by
      nlinarith only [hRhoErSquare]
    _ = 6*rho*B^2+8*Y^2+6*er^2+8*es^2 := by ring

end ExtensionPrinciple.Proofs
