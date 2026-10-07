import ExtensionPrinciple.Proofs.ClosedRegionVolterraContinuity

/-! A selected proved continuous extension for the function-space realization
of the Volterra operator, latest TeX1284–1305. Agreement on the closed region
is proved, not attached as a promised property. Actual integrations stay in
the region; no value of a source field beyond its domain is assigned here. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- An ordinary continuous test function has a continuous ambient extension
by the proved Tietze theorem. It is used only at certified region points. -/
def closedRegionContinuousExtension {S : Set Point} (hClosed : IsClosed S)
    (f : C(S,ℝ)) : C(Point,ℝ) :=
  Classical.choose (ContinuousMap.exists_restrict_eq hClosed f)

theorem closedRegionContinuousExtension_restrict_eq
    {S : Set Point} (hClosed : IsClosed S) (f : C(S,ℝ)) :
    (closedRegionContinuousExtension hClosed f).restrict S = f :=
  Classical.choose_spec (ContinuousMap.exists_restrict_eq hClosed f)

theorem closedRegionContinuousExtension_apply_eq
    {S : Set Point} (hClosed : IsClosed S) (f : C(S,ℝ))
    (p : Point) (hp : p ∈ S) :
    closedRegionContinuousExtension hClosed f p = f ⟨p,hp⟩ := by
  exact congrArg (fun g : C(S,ℝ) => g ⟨p,hp⟩)
    (closedRegionContinuousExtension_restrict_eq hClosed f)

end ExtensionPrinciple.Proofs
