import ExtensionPrinciple.Proofs.CollarCoefficientKernel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Internal bound for the literal collar exponent, latest TeX1053–1067.
The positive gap is a local collar condition, discharged from the threshold
branch in the source consumer. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

private theorem kernel_majorant {M L x : ℝ} (hM : 0 ≤ M)
    (hL : 0 < L) (hx : 2*M < x) :
    collarCoefficientKernel M L x ≤ 2*(1/(x-2*M)+2*M/(x-2*M)^2) := by
  have hxPos : 0 < x := by linarith only [hM,hx]
  have hGap : x-2*M ≠ 0 := ne_of_gt (sub_pos.mpr hx)
  have hMargin : 1-2*M/x ≠ 0 := ne_of_gt
    (sub_pos.mpr ((div_lt_one hxPos).mpr hx))
  have hIdentity : collarCoefficientKernel M L x =
      (2*x-2*x^2/L)/(x-2*M)^2 := by
    unfold collarCoefficientKernel
    field_simp [ne_of_gt hxPos,ne_of_gt hL,hGap,hMargin]
  rw [hIdentity]
  have hNum : 2*x-2*x^2/L ≤ 2*x := by
    have hNonneg := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg x)) hL.le
    linarith only [hNonneg]
  calc
    _ ≤ 2*x/(x-2*M)^2 := div_le_div_of_nonneg_right hNum (sq_nonneg _)
    _ = 2*(1/(x-2*M)+2*M/(x-2*M)^2) := by
      field_simp [hGap]
      ring

/-- The source exponent H is bounded by its explicit logarithmic majorant. -/
theorem collarCoefficientKernel_log_bound {M b L : ℝ}
    (hM : 0 ≤ M) (hGap : 2*M < b) (hbL : b ≤ L) :
    (∫ x in b..L, collarCoefficientKernel M L x) ≤
      2*Real.log (L/(b-2*M))+4*M/(b-2*M) := by
  let A := 2*M
  let f := fun x : ℝ => 2*(Real.log (x-A)-A/(x-A))
  let g := fun x : ℝ => 2*(1/(x-A)+A/(x-A)^2)
  have hA : 0 ≤ A := mul_nonneg (by norm_num) hM
  have hb : 0 < b := by linarith only [hM,hGap]
  have hL : 0 < L := hb.trans_le hbL
  have hPositive : ∀ x ∈ Set.Icc b L, 0 < x-A := by
    intro x hx
    dsimp [A]
    exact sub_pos.mpr (hGap.trans_le hx.1)
  have hSub : ContinuousOn (fun x : ℝ => x-A) (Set.Icc b L) :=
    continuousOn_id.sub continuousOn_const
  have hNe : ∀ x ∈ Set.Icc b L, x-A ≠ 0 :=
    fun x hx => ne_of_gt (hPositive x hx)
  have hLog := hSub.log (fun x hx => ne_of_gt (hPositive x hx))
  have hf : ContinuousOn f (Set.Icc b L) := by
    exact continuousOn_const.mul (hLog.sub (continuousOn_const.div hSub hNe))
  have hg : ContinuousOn g (Set.Icc b L) := by
    exact continuousOn_const.mul
      ((continuousOn_const.div hSub hNe).add
        (continuousOn_const.div (hSub.pow 2) (fun x hx => pow_ne_zero 2 (hNe x hx))))
  have hDerivative : ∀ x ∈ Set.Ioo b L, HasDerivAt f (g x) x := by
    intro x hx
    have hn := ne_of_gt (hPositive x ⟨hx.1.le,hx.2.le⟩)
    have hd := (hasDerivAt_id x).sub_const A
    have hfD := ((hd.log hn).sub ((hd.inv hn).const_mul A)).const_mul 2
    convert hfD using 1
    · funext y
      dsimp [f]
      ring
    · dsimp [g]
      ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbL hf hDerivative
    (hg.intervalIntegrable_of_Icc (μ := volume) hbL)
  have hKernel := (collarCoefficientKernel_continuous_nonnegative hM hGap hbL).1
  have hCompare := intervalIntegral.integral_mono_on hbL
    (hKernel.intervalIntegrable_of_Icc (μ := volume) hbL)
    (hg.intervalIntegrable_of_Icc (μ := volume) hbL)
    (fun x hx => kernel_majorant hM hL (hGap.trans_le hx.1))
  have hLp := hPositive L ⟨hbL,le_rfl⟩
  have hbp := hPositive b ⟨le_rfl,hbL⟩
  have hLogBound : Real.log (L-A) ≤ Real.log L :=
    Real.log_le_log hLp (sub_le_self L hA)
  have hNonneg : 0 ≤ A/(L-A) := div_nonneg hA hLp.le
  rw [Real.log_div (ne_of_gt hL) (ne_of_gt hbp)]
  rw [hFTC] at hCompare
  dsimp [f,A] at hCompare hLogBound hNonneg ⊢
  simp only [div_eq_mul_inv] at hCompare hNonneg ⊢
  linarith only [hCompare,hLogBound,hNonneg]

end ExtensionPrinciple.Proofs
