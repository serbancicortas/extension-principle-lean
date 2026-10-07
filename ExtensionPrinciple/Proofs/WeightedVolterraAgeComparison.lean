import ExtensionPrinciple.Proofs.WeightedVolterraPowerIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The finite age-coordinate comparison in latest TeX1278–1288.
Source consumers discharge the radius-growth and interval-continuity data. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem weightedVolterra_radius_age_comparison
    {s t r q : ℝ} {R : ℝ → ℝ} (hts : t ≤ s) (hr : 0 < r) (hq : q < 1)
    (hRcont : ContinuousOn R (Set.Icc t s))
    (hGrowth : ∀ x ∈ Set.Icc t s, r+(s-x)/2 ≤ R x) :
    (∫ x in t..s, R x^(q-2)) ≤ 2*r^(q-1)/(1-q) := by
  have hLowerPos : ∀ x ∈ Set.Icc t s, 0 < r+(s-x)/2 := by
    intro x hx
    linarith only [hr,hx.2]
  have hRpos : ∀ x ∈ Set.Icc t s, 0 < R x :=
    fun x hx => (hLowerPos x hx).trans_le (hGrowth x hx)
  have hRpow : ContinuousOn (fun x => R x^(q-2)) (Set.Icc t s) :=
    hRcont.rpow_const (fun x hx => Or.inl (hRpos x hx).ne')
  have hLowerCont : ContinuousOn (fun x : ℝ => r+(s-x)/2) (Set.Icc t s) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).div_const 2)
  have hLowerPow : ContinuousOn (fun x : ℝ => (r+(s-x)/2)^(q-2)) (Set.Icc t s) :=
    hLowerCont.rpow_const (fun x hx => Or.inl (hLowerPos x hx).ne')
  have hCompare := intervalIntegral.integral_mono_on (μ := volume) hts
    (hRpow.intervalIntegrable_of_Icc hts) (hLowerPow.intervalIntegrable_of_Icc hts)
    (fun x hx => Real.rpow_le_rpow_of_nonpos (hLowerPos x hx)
      (hGrowth x hx) (by linarith only [hq]))
  have hChange := intervalIntegral.integral_comp_sub_left
    (fun ξ : ℝ => (r+ξ/2)^(q-2)) (a := t) (b := s) s
  rw [sub_self] at hChange
  exact hCompare.trans (hChange.le.trans
    (weightedVolterra_age_power_integral hr (sub_nonneg.mpr hts) hq))

end ExtensionPrinciple.Proofs
