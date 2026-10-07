import ExtensionPrinciple.Proofs.CollarWeightedCauchySchwarz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Boundary-charge increment calculus used at latest TeX1335–1336.
The derivative square budget is conditional generic calculus data; the actual
source consumer must produce it from the proved P12 charge-energy estimate. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem closedInterval_derivative_energy_increment
    {a b x y E : ℝ} {f d : ℝ → ℝ}
    (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b)
    (hDeriv : ∀ z ∈ Set.Icc a b, HasDerivWithinAt f (d z) (Set.Icc a b) z)
    (hd : ContinuousOn d (Set.Icc a b))
    (hEnergy : (∫ z in a..b, (d z)^2) ≤ E) :
    |f y-f x| ≤ Real.sqrt ((y-x)*E) := by
  have hSub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hax hyb
  have hf : ContinuousOn f (Set.Icc x y) := by
    intro z hz
    exact (hDeriv z (hSub hz)).continuousWithinAt.mono hSub
  have hAt : ∀ z ∈ Set.Ioo x y, HasDerivAt f (d z) z := by
    intro z hz
    have hInterior : z ∈ Set.Ioo a b := ⟨hax.trans_lt hz.1,hz.2.trans_le hyb⟩
    exact (hDeriv z (Set.Ioo_subset_Icc_self hInterior)).hasDerivAt
      (Icc_mem_nhds hInterior.1 hInterior.2)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy hf hAt
    ((hd.mono hSub).intervalIntegrable_of_Icc hxy)
  have hFull := (hd.pow 2).intervalIntegrable_of_Icc (μ := volume) (hax.trans (hxy.trans hyb))
  have hPartLe := intervalIntegral.integral_mono_interval hax hxy hyb
    (Filter.Eventually.of_forall (fun z => sq_nonneg (d z))) hFull
  have hCS := collar_weighted_integral_mul_sq_le (a := x) (b := y)
    (w := fun _ : ℝ => (1:ℝ)) (f := d) (g := fun _ : ℝ => (1:ℝ))
    hxy continuousOn_const (hd.mono hSub) continuousOn_const (fun z _ => by norm_num)
  have hSquare : (f y-f x)^2 ≤ (y-x)*E := by
    have hBound : (∫ z in x..y,d z)^2 ≤ (∫ z in x..y,(d z)^2)*(y-x) := by
      simpa using hCS
    rw [hFTC] at hBound
    exact hBound.trans (by
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_right (hPartLe.trans hEnergy) (sub_nonneg.mpr hxy))
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hSquare

end ExtensionPrinciple.Proofs
