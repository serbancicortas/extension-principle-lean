import ExtensionPrinciple.Proofs.WeightedVolterraAgeMoment

/-! Finite-age comparison for a growing radius, latest TeX1291–1297.
The source consumer supplies continuity and growth from proved chart laws. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem weightedVolterra_radius_age_moment_bound
    {s t r : ℝ} {R : ℝ → ℝ} (hts : t ≤ s) (hr : 0 < r)
    (hRcont : ContinuousOn R (Set.Icc t s))
    (hGrowth : ∀ x ∈ Set.Icc t s, r+(s-x)/2 ≤ R x) :
    (∫ x in t..s, Real.sqrt (s-x)/(R x)^2) ≤
      4*Real.sqrt 2/Real.sqrt r := by
  let B : ℝ → ℝ := fun x => r+(s-x)/2
  have hBcont : ContinuousOn B (Set.Icc t s) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).div_const 2)
  have hBpos : ∀ x ∈ Set.Icc t s, 0 < B x := by
    intro x hx
    dsimp [B]
    linarith only [hr,hx.2]
  have hRpos : ∀ x ∈ Set.Icc t s, 0 < R x :=
    fun x hx => (hBpos x hx).trans_le (hGrowth x hx)
  have hNumer : ContinuousOn (fun x : ℝ => Real.sqrt (s-x)) (Set.Icc t s) :=
    (continuousOn_const.sub continuousOn_id).sqrt
  have hFcont : ContinuousOn (fun x => Real.sqrt (s-x)/(R x)^2) (Set.Icc t s) :=
    hNumer.div (hRcont.pow 2) (fun x hx => pow_ne_zero 2 (hRpos x hx).ne')
  have hGcont : ContinuousOn (fun x => Real.sqrt (s-x)/(B x)^2) (Set.Icc t s) :=
    hNumer.div (hBcont.pow 2) (fun x hx => pow_ne_zero 2 (hBpos x hx).ne')
  have hCompare := intervalIntegral.integral_mono_on (μ := volume) hts
    (hFcont.intervalIntegrable_of_Icc hts) (hGcont.intervalIntegrable_of_Icc hts)
    (fun x hx => div_le_div_of_nonneg_left (Real.sqrt_nonneg (s-x))
      (sq_pos_of_pos (hBpos x hx))
      (by
        have hBR : B x ≤ R x := hGrowth x hx
        nlinarith only [hBR,hBpos x hx,hRpos x hx]))
  have hChange := intervalIntegral.integral_comp_sub_left
    (fun ξ : ℝ => Real.sqrt ξ/(r+ξ/2)^2) (a := t) (b := s) s
  rw [sub_self] at hChange
  exact hCompare.trans (hChange.le.trans
    (weightedVolterra_finite_age_moment_bound hr (sub_nonneg.mpr hts)))

end ExtensionPrinciple.Proofs
