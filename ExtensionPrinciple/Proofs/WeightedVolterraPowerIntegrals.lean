import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Radial and age-coordinate power integrals used in the weighted
Volterra estimate, latest TeX1278–1288. These are elementary proved
calculus identities; actual source radii and rate changes are separate
source producers. No operator norm is assumed here. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem weightedVolterra_radial_power_integral
    {r L q : ℝ} (hr : 0 < r) (hrL : r ≤ L) (hq : q < 2) :
    (∫ x in r..L, x^(q-3)) = (r^(q-2)-L^(q-2))/(2-q) ∧
    (∫ x in r..L, x^(q-3)) ≤ r^(q-2)/(2-q) := by
  have hExponent : q-3 ≠ -1 := by linarith only [hq]
  have hZero : (0:ℝ) ∉ Set.uIcc r L := by
    rw [Set.uIcc_of_le hrL]
    intro h
    exact (not_le_of_gt hr) h.1
  have hIntegral := integral_rpow (Or.inr ⟨hExponent,hZero⟩)
  have hExp : q-3+1 = q-2 := by ring
  rw [hExp] at hIntegral
  have hDen : 0 < 2-q := sub_pos.mpr hq
  have hNegDen : q-2 ≠ 0 := ne_of_lt (sub_neg.mpr hq)
  have hFormula : (∫ x in r..L,x^(q-3)) = (r^(q-2)-L^(q-2))/(2-q) := by
    rw [hIntegral]
    field_simp [hDen.ne',hNegDen]
    ring
  refine ⟨hFormula,?_⟩
  rw [hFormula]
  exact div_le_div_of_nonneg_right
    (sub_le_self _ (Real.rpow_nonneg (hr.le.trans hrL) _)) hDen.le

theorem weightedVolterra_age_power_integral
    {r T q : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (hq : q < 1) :
    (∫ ξ in 0..T,(r+ξ/2)^(q-2)) ≤ 2*r^(q-1)/(1-q) := by
  have hRadial := weightedVolterra_radial_power_integral
    (q := q+1) (L := r+T/2) hr (by linarith only [hT]) (by linarith only [hq])
  have hExp : q+1-3 = q-2 := by ring
  have hPower : q+1-2 = q-1 := by ring
  have hDen : 2-(q+1) = 1-q := by ring
  rw [hExp,hPower,hDen] at hRadial
  have hChange := intervalIntegral.integral_comp_add_div
    (fun x : ℝ => x^(q-2)) (a := 0) (b := T) (by norm_num : (2:ℝ) ≠ 0) r
  norm_num only [zero_div,add_zero,smul_eq_mul] at hChange
  rw [hChange]
  calc
    2*(∫ x in r..r+T/2,x^(q-2)) ≤ 2*(r^(q-1)/(1-q)) :=
      mul_le_mul_of_nonneg_left hRadial.2 (by norm_num)
    _ = 2*r^(q-1)/(1-q) := by ring

end ExtensionPrinciple.Proofs
