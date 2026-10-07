import ExtensionPrinciple.Proofs.WeightedVolterraRadiusAgeMoment

/-! Cubic age moment for the original derivative equation, latest TeX1352–1366.
A universal tail bound suffices; the actual source consumer proves growth. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem weightedVolterra_radius_cubic_age_moment_bound
    {s t r : ℝ} {R : ℝ → ℝ} (hts : t ≤ s) (hr : 0 < r)
    (hRcont : ContinuousOn R (Set.Icc t s))
    (hGrowth : ∀ x ∈ Set.Icc t s, r+(s-x)/2 ≤ R x) :
    (∫ x in t..s, Real.sqrt (s-x)/(R x)^3) ≤
      (4*Real.sqrt 2/Real.sqrt r)/r := by
  have hRlower : ∀ x ∈ Set.Icc t s, r ≤ R x := by
    intro x hx
    have := hGrowth x hx
    linarith only [this,hx.2]
  have hRpos : ∀ x ∈ Set.Icc t s, 0 < R x :=
    fun x hx => hr.trans_le (hRlower x hx)
  have hNumer : ContinuousOn (fun x : ℝ => Real.sqrt (s-x)) (Set.Icc t s) :=
    (continuousOn_const.sub continuousOn_id).sqrt
  have hCubic := hNumer.div (hRcont.pow 3)
    (fun x hx => pow_ne_zero 3 (hRpos x hx).ne')
  have hSquare := hNumer.div (hRcont.pow 2)
    (fun x hx => pow_ne_zero 2 (hRpos x hx).ne')
  have hCompare := intervalIntegral.integral_mono_on (μ := volume) hts
    (hCubic.intervalIntegrable_of_Icc hts)
    ((hSquare.div_const r).intervalIntegrable_of_Icc hts) (fun x hx => by
      have hDen : 0 < (R x)^3 := pow_pos (hRpos x hx) 3
      have hOther : 0 < (R x)^2*r := mul_pos (sq_pos_of_pos (hRpos x hx)) hr
      change Real.sqrt (s-x)/(R x)^3 ≤ (Real.sqrt (s-x)/(R x)^2)/r
      rw [div_div]
      apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hOther
      have hProd := mul_le_mul_of_nonneg_left (hRlower x hx) (sq_nonneg (R x))
      nlinarith only [hProd])
  rw [intervalIntegral.integral_div] at hCompare
  exact hCompare.trans (div_le_div_of_nonneg_right
    (weightedVolterra_radius_age_moment_bound hts hr hRcont hGrowth) hr.le)

end ExtensionPrinciple.Proofs
