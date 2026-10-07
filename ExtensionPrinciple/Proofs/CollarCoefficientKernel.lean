import ExtensionPrinciple.Proofs.CollarRayGeometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Concrete radial coefficient kernel in latest TeX 968–972,1025–1027.
The gap certifies its actual integration interval; no coefficient budget is
assumed. The kernel will be integrated after an internal ray substitution. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The literal integrand defining H in the source collar lemma. -/
def collarCoefficientKernel (M L x : ℝ) : ℝ :=
  2*(x⁻¹-L⁻¹)/(1-2*M/x)^2

/-- The source gap makes the radial kernel continuous, finite and nonnegative
on its full closed integration interval. -/
theorem collarCoefficientKernel_continuous_nonnegative {M b L : ℝ}
    (hM : 0 ≤ M) (hGap : 2*M < b) (hbL : b ≤ L) :
    ContinuousOn (collarCoefficientKernel M L) (Set.Icc b L) ∧
      ∀ x ∈ Set.Icc b L, 0 ≤ collarCoefficientKernel M L x := by
  have hb : 0 < b := by nlinarith only [hM,hGap]
  have hL : 0 < L := hb.trans_le hbL
  have hxPos : ∀ x ∈ Set.Icc b L, 0 < x := fun x hx => hb.trans_le hx.1
  have hdPos : ∀ x ∈ Set.Icc b L, 0 < 1-2*M/x := by
    intro x hx
    exact sub_pos.mpr ((div_lt_one (hxPos x hx)).mpr (hGap.trans_le hx.1))
  have hInv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc b L) :=
    continuousOn_id.inv₀ (fun x hx => ne_of_gt (hxPos x hx))
  have hd : ContinuousOn (fun x : ℝ => 1-2*M/x) (Set.Icc b L) :=
    (continuousOn_const (c := (1:ℝ))).sub
      ((continuousOn_const (c := 2*M)).div continuousOn_id
        (fun x hx => ne_of_gt (hxPos x hx)))
  constructor
  · exact (continuousOn_const.mul (hInv.sub continuousOn_const)).div (hd.pow 2)
      (fun x hx => pow_ne_zero 2 (ne_of_gt (hdPos x hx)))
  · intro x hx
    have hInverse : L⁻¹ ≤ x⁻¹ := (inv_le_inv₀ hL (hxPos x hx)).mpr hx.2
    exact div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (sub_nonneg.mpr hInverse)) (sq_nonneg _)

end ExtensionPrinciple.Proofs
