import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Generic inverse-radius FTC used by the stopped characteristic chart.
Source correspondence: bounded-blueshift-extension.tex, lines 1143–1148.
The radius and its derivative are ordinary calculus data; no interval
integrability is assumed, since continuity and positivity produce it. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Reciprocal-radius primitive on a closed interval. The derivative data are
needed only on the open interval; endpoint behavior follows from continuity. -/
theorem intervalIntegral_div_radius_sq_of_hasDerivAt
    {a b : ℝ} (hab : a ≤ b) {r w : ℝ → ℝ}
    (hRcont : ContinuousOn r (Set.Icc a b))
    (hWcont : ContinuousOn w (Set.Icc a b))
    (hRpos : ∀ x ∈ Set.Icc a b, 0 < r x)
    (hRderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt r (w x) x) :
    (∫ x in a..b, w x / (r x) ^ 2) = (r a)⁻¹ - (r b)⁻¹ := by
  let g : ℝ → ℝ := fun x => -(r x)⁻¹
  let q : ℝ → ℝ := fun x => w x / (r x) ^ 2
  have hRne : ∀ x ∈ Set.Icc a b, r x ≠ 0 :=
    fun x hx => ne_of_gt (hRpos x hx)
  have hGcont : ContinuousOn g (Set.Icc a b) := by
    exact (hRcont.inv₀ hRne).neg
  have hQcont : ContinuousOn q (Set.Icc a b) := by
    apply hWcont.div (hRcont.pow 2)
    intro x hx
    exact pow_ne_zero 2 (hRne x hx)
  have hDerivG : ∀ x ∈ Set.Ioo a b, HasDerivAt g (q x) x := by
    intro x hx
    have hInv := (hasDerivAt_inv (hRne x ⟨hx.1.le, hx.2.le⟩)).comp x
      (hRderiv x hx)
    have hNeg := hInv.neg
    have hCoeff : - (-(r x ^ 2)⁻¹ * w x) = q x := by
      dsimp [q]
      field_simp [hRne x ⟨hx.1.le, hx.2.le⟩]
    convert hNeg using 1
    · rfl
    · exact hCoeff.symm
  have hQint : IntervalIntegrable q volume a b :=
    hQcont.intervalIntegrable_of_Icc hab
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hab hGcont hDerivG hQint
  calc
    (∫ x in a..b, w x / (r x) ^ 2) = ∫ x in a..b, q x := by rfl
    _ = g b - g a := hFTC
    _ = (r a)⁻¹ - (r b)⁻¹ := by dsimp [g]; ring

end ExtensionPrinciple.Proofs
