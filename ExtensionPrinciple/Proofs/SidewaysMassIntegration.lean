import ExtensionPrinciple.Proofs.SidewaysRadiusIntegral
import ExtensionPrinciple.Proofs.SidewaysWeightedEnergy
import Mathlib.Tactic

/-! Generic integration of the stopped-chart mass density lower bound.
The ordinary calculus inputs are discharged by the source-facing chart modules.
Source correspondence: latest TeX 1143–1148. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Integrating a pointwise mass-density lower bound, using reciprocal-radius
FTC and the weighted positive-part energy estimate, gives a lower bound for
the terminal mass. -/
theorem sideways_mass_integral_lower_bound
    {a b κ q K M₀ M₁ E : ℝ} {r w f d : ℝ → ℝ}
    (hab : a ≤ b)
    (hRcont : ContinuousOn r (Set.Icc a b))
    (hRpos : ∀ x ∈ Set.Icc a b, 0 < r x)
    (hWcont : ContinuousOn w (Set.Icc a b))
    (hFcont : ContinuousOn f (Set.Icc a b))
    (hDcont : ContinuousOn d (Set.Icc a b))
    (hDensity : ∀ x ∈ Set.Icc a b,
      w x * (κ * q ^ 2 / (4 * (r x) ^ 2) - (max (f x) 0) ^ 2 / 2) ≤ d x)
    (hRadiusFTC : (∫ x in a..b, w x / (r x) ^ 2) = (r a)⁻¹ - (r b)⁻¹)
    (hMassFTC : M₁ - M₀ = ∫ x in a..b, d x)
    (hEnergy : (∫ x in a..b, (max (f x) 0) ^ 2 * w x) ≤ K * E)
    (hM₀ : 0 ≤ M₀) :
    κ * q ^ 2 / 4 * ((r a)⁻¹ - (r b)⁻¹) - K / 2 * E ≤ M₁ := by
  let I := Set.Icc a b
  let g : ℝ → ℝ := fun x => w x / (r x) ^ 2
  let p : ℝ → ℝ := fun x => (max (f x) 0) ^ 2 * w x
  let ρ : ℝ → ℝ := fun x =>
    w x * (κ * q ^ 2 / (4 * (r x) ^ 2) - (max (f x) 0) ^ 2 / 2)
  have hMaxCont : ContinuousOn (fun x => max (f x) 0) I := by
    change ContinuousOn ((fun z : ℝ × ℝ => max z.1 z.2) ∘ fun x => (f x, 0)) I
    exact continuous_max.continuousOn.comp (hFcont.prodMk continuousOn_const)
      (by intro x hx; exact Set.mem_univ _)
  have hPCont : ContinuousOn p I := by
    dsimp [p]
    exact (hMaxCont.pow 2).mul hWcont
  have hMaxHalfCont : ContinuousOn (fun x => (max (f x) 0) ^ 2 / 2) I :=
    (hMaxCont.pow 2).div_const 2
  have hGCont : ContinuousOn g I := by
    dsimp [g]
    apply hWcont.div (hRcont.pow 2)
    intro x hx
    exact pow_ne_zero 2 (ne_of_gt (hRpos x hx))
  have hDenCont : ContinuousOn (fun x => 4 * (r x) ^ 2) I :=
    continuousOn_const.mul (hRcont.pow 2)
  have hCoreCont : ContinuousOn (fun x => κ * q ^ 2 / (4 * (r x) ^ 2)) I := by
    apply continuousOn_const.div hDenCont
    intro x hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (ne_of_gt (hRpos x hx)))
  have hInnerCont : ContinuousOn
      (fun x => κ * q ^ 2 / (4 * (r x) ^ 2) - (max (f x) 0) ^ 2 / 2) I := by
    exact hCoreCont.sub hMaxHalfCont
  have hRhoCont : ContinuousOn ρ I := by
    dsimp [ρ]
    exact hWcont.mul hInnerCont
  have hRhoInt : IntervalIntegrable ρ volume a b := hRhoCont.intervalIntegrable_of_Icc hab
  have hDInt : IntervalIntegrable d volume a b := hDcont.intervalIntegrable_of_Icc hab
  have hCGInt : IntervalIntegrable (fun x => (κ * q ^ 2 / 4) * g x) volume a b :=
    (continuousOn_const.mul hGCont).intervalIntegrable_of_Icc hab
  have hHalfPInt : IntervalIntegrable (fun x => (1 / 2 : ℝ) * p x) volume a b :=
    (continuousOn_const.mul hPCont).intervalIntegrable_of_Icc hab
  have hDensityRewrite : ∀ x ∈ I,
      ρ x = (κ * q ^ 2 / 4) * g x - (1 / 2 : ℝ) * p x := by
    intro x hx
    have hrne : r x ≠ 0 := ne_of_gt (hRpos x hx)
    dsimp [ρ, g, p]
    field_simp [hrne]
  have hSplit : (∫ x in a..b, ρ x) =
      (κ * q ^ 2 / 4) * (∫ x in a..b, g x) -
        (1 / 2 : ℝ) * (∫ x in a..b, p x) := by
    calc
      (∫ x in a..b, ρ x) =
          ∫ x in a..b, ((κ * q ^ 2 / 4) * g x - (1 / 2 : ℝ) * p x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact hDensityRewrite x (by simpa [I, Set.uIcc_of_le hab] using hx)
      _ = (∫ x in a..b, (κ * q ^ 2 / 4) * g x) -
          ∫ x in a..b, (1 / 2 : ℝ) * p x :=
        intervalIntegral.integral_sub hCGInt hHalfPInt
      _ = (κ * q ^ 2 / 4) * (∫ x in a..b, g x) -
          (1 / 2 : ℝ) * (∫ x in a..b, p x) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hCompare := intervalIntegral.integral_mono_on hab hRhoInt hDInt (by
    intro x hx
    exact hDensity x (by simpa [I, Set.uIcc_of_le hab] using hx))
  calc
    κ * q ^ 2 / 4 * ((r a)⁻¹ - (r b)⁻¹) - K / 2 * E
        = (κ * q ^ 2 / 4) * (∫ x in a..b, g x) - K / 2 * E := by
            rw [← hRadiusFTC]
    _ ≤ (κ * q ^ 2 / 4) * (∫ x in a..b, g x) -
          (1 / 2 : ℝ) * (∫ x in a..b, p x) := by nlinarith only [hEnergy]
    _ = ∫ x in a..b, ρ x := hSplit.symm
    _ ≤ ∫ x in a..b, d x := hCompare
    _ = M₁ - M₀ := hMassFTC.symm
    _ ≤ M₁ := by linarith

end ExtensionPrinciple.Proofs
