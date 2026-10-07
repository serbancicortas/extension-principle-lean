import ExtensionPrinciple.StatementInterface

/-! Literal null-rate rescaling algebra, source TeX 831–844.
These fields still use original labels. Coordinate pullback and derivative
transport are separate obligations; no new solution assertion is made here. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Radius, mass and scalar are unchanged; characteristic rates divide by
positive coordinate densities when used in the source chart. -/
def rescaleNullRates (F : NullFields) (outgoing incoming : ℝ → ℝ) : NullFields :=
  { r := F.r, m := F.m, phi := F.phi,
    lambda := fun u v => F.lambda u v / incoming v,
    nu := fun u v => F.nu u v / outgoing u,
    theta := fun u v => F.theta u v / incoming v,
    zeta := fun u v => F.zeta u v / outgoing u }

/-- The mass ratio and the two source scalar ratios are invariant under
nonzero incoming rescaling, before composing with coordinate inverses. -/
theorem rescaleNullRates_invariants (F : NullFields)
    (outgoing incoming : ℝ → ℝ) (u v : ℝ) (hi : incoming v ≠ 0) :
    mu (rescaleNullRates F outgoing incoming) u v = mu F u v ∧
    scalarRatio (rescaleNullRates F outgoing incoming) u v = scalarRatio F u v ∧
    alphaRatio (rescaleNullRates F outgoing incoming) u v = alphaRatio F u v := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [scalarRatio, rescaleNullRates]
    exact div_div_div_cancel_right₀ hi _ _
  · simp only [alphaRatio, alpha, rescaleNullRates]
    rw [div_mul_eq_mul_div, ← add_div]
    simp only [div_div_div_cancel_right₀ hi]

end ExtensionPrinciple.Proofs
