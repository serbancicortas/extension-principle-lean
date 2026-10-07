import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Generic weighted radial primitive used by the small-mass Volterra
argument, latest TeX 1278–1283. All continuity and derivative data are
ordinary interval data to be discharged from the source chart by consumers. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The weighted radial power integral follows from the actual radius
derivative and positivity on the closed interval; no integrability premise is
needed. -/
theorem intervalIntegral_weighted_radius_rpow
    {a b q : ℝ} (hab : a ≤ b) {r w : ℝ → ℝ}
    (hRcont : ContinuousOn r (Set.Icc a b))
    (hWcont : ContinuousOn w (Set.Icc a b))
    (hRpos : ∀ x ∈ Set.Icc a b, 0 < r x)
    (hRderiv : ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt r (w x) (Set.Icc a b) x)
    (hq : q < 2) :
    (∫ x in a..b, w x * r x ^ (q - 3)) =
      (r a ^ (q - 2) - r b ^ (q - 2)) / (2 - q) := by
  let g : ℝ → ℝ := fun x => -(r x ^ (q - 2)) / (2 - q)
  let f : ℝ → ℝ := fun x => w x * r x ^ (q - 3)
  have hDen : 2 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  have hRne : ∀ x ∈ Set.Icc a b, r x ≠ 0 :=
    fun x hx => ne_of_gt (hRpos x hx)
  have hRpowCont : ContinuousOn (fun x => r x ^ (q - 2)) (Set.Icc a b) :=
    hRcont.rpow_const (fun x hx => Or.inl (hRne x hx))
  have hGcont : ContinuousOn g (Set.Icc a b) := by
    exact (hRpowCont.neg).div_const (2 - q)
  have hFcont : ContinuousOn f (Set.Icc a b) :=
    hWcont.mul (hRcont.rpow_const (fun x hx => Or.inl (hRne x hx)))
  have hGderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (f x) x := by
    intro x hx
    have hxIcc : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
    have hRAt : HasDerivAt r (w x) x :=
      (hRderiv x hxIcc).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hPow := (Real.hasDerivAt_rpow_const
      (x := r x) (p := q - 2) (Or.inl (hRne x hxIcc))).comp x hRAt
    have hNegDiv := hPow.neg.div_const (2 - q)
    have hCoeff : -((q - 2) * r x ^ (q - 3) * w x) / (2 - q) = f x := by
      dsimp [f]
      field_simp [hDen]
      ring
    have hExponent : q - 2 - 1 = q - 3 := by ring
    convert hNegDiv using 1
    · rfl
    · simpa only [hExponent] using hCoeff.symm
  have hFint : IntervalIntegrable f volume a b :=
    hFcont.intervalIntegrable_of_Icc hab
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hab hGcont hGderiv hFint
  calc
    (∫ x in a..b, w x * r x ^ (q - 3)) = ∫ x in a..b, f x := by rfl
    _ = g b - g a := hFTC
    _ = (r a ^ (q - 2) - r b ^ (q - 2)) / (2 - q) := by
      dsimp [g]
      ring

end ExtensionPrinciple.Proofs
