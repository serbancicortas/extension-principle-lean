import ExtensionPrinciple.Proofs.WeightedVolterraPowerIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! A source-independent finite-age moment estimate used in latest
TeX1291–1297. It follows by a pointwise square-root comparison and the
proved age power-integral bound; no moment-integrability hypothesis is used. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The finite-age square-root moment is bounded by the explicit integrable
power tail, uniformly in the finite cutoff. -/
theorem weightedVolterra_finite_age_moment_bound
    {r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T) :
    (∫ ξ in 0..T, Real.sqrt ξ / (r+ξ/2)^2) ≤
      4*Real.sqrt 2/Real.sqrt r := by
  let I : Set ℝ := Set.Icc 0 T
  let G : ℝ → ℝ := fun ξ => (r+ξ/2)^((1:ℝ)/2-2)
  let Gscaled : ℝ → ℝ := fun ξ => Real.sqrt 2*G ξ
  have hBase : ContinuousOn (fun ξ : ℝ => r+ξ/2) I := by
    exact continuousOn_const.add (continuousOn_id.div_const 2)
  have hBasePos : ∀ ξ ∈ I, 0 < r+ξ/2 := by
    intro ξ hξ
    dsimp [I] at hξ
    nlinarith only [hr, hξ.1]
  have hBaseNe : ∀ ξ ∈ I, r+ξ/2 ≠ 0 := by
    intro ξ hξ
    exact (hBasePos ξ hξ).ne'
  have hDenCont : ContinuousOn (fun ξ : ℝ => (r+ξ/2)^2) I := hBase.pow 2
  have hDenNe : ∀ ξ ∈ I, (r+ξ/2)^2 ≠ 0 := by
    intro ξ hξ
    exact pow_ne_zero 2 (hBaseNe ξ hξ)
  have hNumerCont : ContinuousOn (fun ξ : ℝ => Real.sqrt ξ) I :=
    Real.continuous_sqrt.continuousOn
  have hMomentCont : ContinuousOn (fun ξ : ℝ => Real.sqrt ξ/(r+ξ/2)^2) I :=
    hNumerCont.div hDenCont hDenNe
  have hAgeCont : ContinuousOn G I := by
    dsimp [G]
    exact hBase.rpow_const (fun ξ hξ => Or.inl (hBaseNe ξ hξ))
  have hMomentInt : IntervalIntegrable
      (fun ξ : ℝ => Real.sqrt ξ/(r+ξ/2)^2) volume 0 T :=
    hMomentCont.intervalIntegrable_of_Icc hT
  have hAgeInt : IntervalIntegrable G volume 0 T :=
    hAgeCont.intervalIntegrable_of_Icc hT
  have hAgeScaledCont : ContinuousOn Gscaled I := by
    dsimp [Gscaled]
    exact continuousOn_const.mul hAgeCont
  have hAgeScaledInt : IntervalIntegrable Gscaled volume 0 T :=
    hAgeScaledCont.intervalIntegrable_of_Icc hT
  have hPointwise : ∀ ξ ∈ I,
      Real.sqrt ξ/(r+ξ/2)^2 ≤ Gscaled ξ := by
    intro ξ hξ
    dsimp [I] at hξ
    have hξ0 : 0 ≤ ξ := hξ.1
    have hx : 0 < r+ξ/2 := by positivity
    have hSquareRoot : Real.sqrt ξ ≤ Real.sqrt 2*Real.sqrt (r+ξ/2) := by
      have hComparison : ξ ≤ 2*(r+ξ/2) := by nlinarith only [hr, hξ0]
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt hComparison
    have hPower : Real.sqrt (r+ξ/2)/(r+ξ/2)^2 =
        (r+ξ/2)^((1:ℝ)/2-2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (r+ξ/2) 2,
        ← Real.rpow_sub hx]
      norm_num
    calc
      Real.sqrt ξ/(r+ξ/2)^2 ≤
          (Real.sqrt 2*Real.sqrt (r+ξ/2))/(r+ξ/2)^2 :=
        div_le_div_of_nonneg_right hSquareRoot (sq_nonneg (r+ξ/2))
      _ = Real.sqrt 2*(Real.sqrt (r+ξ/2)/(r+ξ/2)^2) := by ring
      _ = Gscaled ξ := by rw [hPower]
  have hCompare := intervalIntegral.integral_mono_on hT
    hMomentInt hAgeScaledInt hPointwise
  have hAge := weightedVolterra_age_power_integral hr hT
    (q := (1:ℝ)/2) (by norm_num)
  have hDenominator : 1-(1:ℝ)/2 = (1:ℝ)/2 := by norm_num
  have hAgeBoundRaw : (∫ ξ in 0..T, G ξ) ≤
      2*r^(-(1:ℝ)/2)/(1-(1:ℝ)/2) := by
    convert hAge using 1
    norm_num [G]
  have hAgeBound : (∫ ξ in 0..T, G ξ) ≤ 4*r^(-(1:ℝ)/2) := by
    calc
      (∫ ξ in 0..T, G ξ) ≤ 2*r^(-(1:ℝ)/2)/(1-(1:ℝ)/2) := hAgeBoundRaw
      _ = 4*r^(-(1:ℝ)/2) := by rw [hDenominator]; ring
  calc
    (∫ ξ in 0..T, Real.sqrt ξ/(r+ξ/2)^2) ≤
        ∫ ξ in 0..T, Gscaled ξ := hCompare
    _ = Real.sqrt 2*(∫ ξ in 0..T, G ξ) := by
      dsimp [Gscaled]
      exact intervalIntegral.integral_const_mul _ _
    _ ≤ Real.sqrt 2*(4*r^(-(1:ℝ)/2)) :=
      mul_le_mul_of_nonneg_left hAgeBound (Real.sqrt_nonneg _)
    _ = 4*Real.sqrt 2/Real.sqrt r := by
      have hExp : -(1:ℝ)/2 = -((1:ℝ)/2) := by ring
      rw [hExp, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow r]
      ring

end ExtensionPrinciple.Proofs
