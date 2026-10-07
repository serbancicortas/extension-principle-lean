import ExtensionPrinciple.Proofs.BasicCalculus

/-! Compact maximum and strict-improvement closure for the P04 width bootstrap.
Latest TeX 665–680. These generic calculus lemmas supply no solution estimate;
the eventual consumer must prove continuity, initial control and improvement. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- A jointly continuous function has a continuous compact-parameter maximum.
The image supremum is certified by compactness, not an arbitrary real sSup. -/
theorem continuous_compact_parameter_maximum
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {f : X → Y → ℝ}
    (hf : Continuous (fun p : X × Y => f p.1 p.2)) :
    Continuous (fun x => sSup (f x '' K)) := by
  exact hK.continuous_sSup hf

/-- A continuous width maximum cannot reach a threshold if every value at
or below the threshold admits strict improvement. This is the intermediate-
value form of the paper's relatively open-and-closed width argument. -/
theorem continuous_width_strict_bootstrap
    {a b L J : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hInitial : f a < L)
    (hJL : J < L)
    (hImprove : ∀ w ∈ Set.Icc a b, f w ≤ L → f w ≤ J) :
    ∀ w ∈ Set.Icc a b, f w < L := by
  intro w hw
  by_contra hNot
  have hLw : L ≤ f w := le_of_not_gt hNot
  have hCont : ContinuousOn f (Set.Icc a w) :=
    hf.mono (Set.Icc_subset_Icc le_rfl hw.2)
  obtain ⟨z, hz, hEq⟩ := intermediate_value_Icc hw.1 hCont ⟨hInitial.le, hLw⟩
  have hzFull : z ∈ Set.Icc a b := ⟨hz.1, hz.2.trans hw.2⟩
  have hBound := hImprove z hzFull (by rw [hEq])
  rw [hEq] at hBound
  exact (not_le_of_gt hJL) hBound

end ExtensionPrinciple.Proofs
