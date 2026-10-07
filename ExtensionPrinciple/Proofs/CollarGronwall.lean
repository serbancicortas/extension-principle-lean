import ExtensionPrinciple.Proofs.CharacteristicCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Variable-coefficient forced Gronwall, proved internally for the collar
argument in latest TeX 1025–1028. The caller produces the actual deficit,
its differential inequality and every continuity/sign certificate. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory Filter Topology

/-- Integrating-factor bound on a finite certified segment, with zero initial deficit. -/
theorem collar_forced_gronwall {a b : ℝ} {D q h g : ℝ → ℝ}
    (hab : a ≤ b) (hD : ContinuousOn D (Set.Icc a b))
    (hq : ContinuousOn q (Set.Icc a b)) (hh : ContinuousOn h (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b))
    (hDerivative : ∀ x ∈ Set.Ioo a b, HasDerivAt D (q x) x)
    (hInequality : ∀ x ∈ Set.Ioo a b, q x ≤ g x+h x*D x)
    (hhNonneg : ∀ x ∈ Set.Icc a b, 0 ≤ h x)
    (hgNonneg : ∀ x ∈ Set.Icc a b, 0 ≤ g x) (hInitial : D a=0) :
    D b ≤ Real.exp (∫ x in a..b, h x)*(∫ x in a..b, g x) := by
  have hInt : IntervalIntegrable h volume a b := hh.intervalIntegrable_of_Icc hab
  let P : ℝ → ℝ := fun x => ∫ t in a..x, h t
  let E : ℝ → ℝ := fun x => Real.exp (-P x)
  let K : ℝ → ℝ := fun x => E x*D x
  let k : ℝ → ℝ := fun x => E x*(q x-h x*D x)
  have hP : ContinuousOn P (Set.Icc a b) := by
    simpa only [Set.uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hInt Set.left_mem_uIcc
  have hE : ContinuousOn E (Set.Icc a b) := hP.neg.rexp
  have hK : ContinuousOn K (Set.Icc a b) := hE.mul hD
  have hk : ContinuousOn k (Set.Icc a b) := hE.mul (hq.sub (hh.mul hD))
  have hPNonneg : ∀ x ∈ Set.Icc a b, 0 ≤ P x := by
    intro x hx
    exact intervalIntegral.integral_nonneg hx.1
      (fun t ht => hhNonneg t ⟨ht.1,ht.2.trans hx.2⟩)
  have hKDerivative : ∀ x ∈ Set.Ioo a b, HasDerivAt K (k x) x := by
    intro x hx
    have hxI : x ∈ Set.Icc a b := ⟨hx.1.le,hx.2.le⟩
    have hPartialInt : IntervalIntegrable h volume a x :=
      (hh.mono (Set.Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le
    have hContinuousAt : ContinuousAt h x := hh.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hMeas : StronglyMeasurableAtFilter h (𝓝 x) volume := by
      let : Fact (x ∈ Set.Icc a b) := ⟨hxI⟩
      have hm := hh.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc x
      rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hx.1 hx.2)] at hm
    have hPAt := intervalIntegral.integral_hasDerivAt_right hPartialInt hMeas hContinuousAt
    have hProduct := (hPAt.neg.exp).mul (hDerivative x hx)
    apply hProduct.congr_deriv
    dsimp [k,E,P]
    ring
  have hPointwise : ∀ x ∈ Set.Ioo a b, k x ≤ g x := by
    intro x hx
    have hxI : x ∈ Set.Icc a b := ⟨hx.1.le,hx.2.le⟩
    have hEpos : 0 < E x := Real.exp_pos _
    have hEle : E x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hPNonneg x hxI))
    have hQ : q x-h x*D x ≤ g x := by linarith only [hInequality x hx]
    calc
      k x ≤ E x*g x := mul_le_mul_of_nonneg_left hQ hEpos.le
      _ ≤ 1*g x := mul_le_mul_of_nonneg_right hEle (hgNonneg x hxI)
      _ = g x := one_mul _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hab hK hKDerivative (hk.intervalIntegrable_of_Icc (μ := volume) hab)
  have hIntegralBound : (∫ x in a..b, k x) ≤ ∫ x in a..b, g x :=
    intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hab
      (hk.intervalIntegrable_of_Icc (μ := volume) hab)
      (hg.intervalIntegrable_of_Icc (μ := volume) hab) hPointwise
  have hKa : K a=0 := by simp only [K,hInitial,mul_zero]
  have hWeighted : E b*D b ≤ ∫ x in a..b, g x := by
    rw [hFTC,hKa,sub_zero] at hIntegralBound
    exact hIntegralBound
  have hExpInverse : Real.exp (P b)*E b=1 := by
    dsimp [E]
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hScaled := mul_le_mul_of_nonneg_left hWeighted (Real.exp_pos (P b)).le
  calc
    D b = Real.exp (P b)*(E b*D b) := by rw [← mul_assoc,hExpInverse,one_mul]
    _ ≤ Real.exp (P b)*(∫ x in a..b, g x) := hScaled
    _ = _ := rfl

end ExtensionPrinciple.Proofs
