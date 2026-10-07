import ExtensionPrinciple.Proofs.SidewaysRadiusIntegral

/-! Reciprocal-radius form of the paper's annular lower bound,
latest TeX1728–1741. All scalar/calculus premises are supplied internally
by the source-facing terminal-cone consumer. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

private theorem annulus_reciprocal_lower {ra rb M : ℝ}
    (_ha : 0 < ra) (hb : 0 < rb) (hM : 0 ≤ M) (hDouble : 2*rb ≤ ra) :
    M/rb ≤ 2*M*(rb⁻¹-ra⁻¹) := by
  have hReciprocal : ra⁻¹ ≤ (2*rb)⁻¹ := inv_anti₀ (by positivity) hDouble
  have hCore : 1/rb ≤ 2*(rb⁻¹-ra⁻¹) := by
    have hExact : 2*(2*rb)⁻¹ = rb⁻¹ := by field_simp
    rw [one_div]
    linarith
  have hScale := mul_le_mul_of_nonneg_left hCore hM
  convert hScale using 1 <;> ring

theorem interval_annular_density_lower_bound
    {a b M : ℝ} {r w d : ℝ → ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hRpos : ∀ x ∈ Set.Icc a b, 0 < r x)
    (hDouble : 2*r b ≤ r a)
    (hRcont : ContinuousOn r (Set.Icc a b))
    (hWcont : ContinuousOn w (Set.Icc a b))
    (hDcont : ContinuousOn d (Set.Icc a b))
    (hFTC : (∫ x in a..b, w x/(r x)^2) = (r b)⁻¹-(r a)⁻¹)
    (hDensity : ∀ x ∈ Set.Icc a b, 2*M*(w x/(r x)^2) ≤ d x) :
    M/r b ≤ ∫ x in a..b, d x := by
  have hQcont : ContinuousOn (fun x => w x/(r x)^2) (Set.Icc a b) :=
    hWcont.div (hRcont.pow 2) (fun x hx => pow_ne_zero 2 (ne_of_gt (hRpos x hx)))
  have hLeft : IntervalIntegrable (fun x => 2*M*(w x/(r x)^2)) volume a b :=
    (continuousOn_const.mul hQcont).intervalIntegrable_of_Icc hab
  have hRight : IntervalIntegrable d volume a b := hDcont.intervalIntegrable_of_Icc hab
  have hCompare := intervalIntegral.integral_mono_on hab hLeft hRight hDensity
  rw [intervalIntegral.integral_const_mul,hFTC] at hCompare
  exact (annulus_reciprocal_lower (hRpos a ⟨le_rfl,hab⟩)
    (hRpos b ⟨hab,le_rfl⟩) hM hDouble).trans hCompare

end ExtensionPrinciple.Proofs
