import ExtensionPrinciple.Proofs.PositiveTimePrimitive

/-! P07 primitive agreement, source TeX824–850.
Agreement of the extended time on the certified interval follows by FTC;
no agreement certificate becomes a source hypothesis. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory Topology

/-- A literal primitive agrees with an existing time when its density agrees
with that time's proved derivative on the actual interval. -/
theorem densityTimePrimitive_agrees {a b : ℝ} {f d e : ℝ → ℝ}
    (hDerivative : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (d x) (Set.Icc a b) x)
    (he : ContinuousOn e (Set.Icc a b))
    (hEq : ∀ x ∈ Set.Icc a b, e x = d x) :
    ∀ x ∈ Set.Icc a b, densityTimePrimitive a (f a) e x = f x := by
  have hCont : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hDerivative x hx).continuousWithinAt
  intro x hx
  have hSegment : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl hx.2
  have hAt : ∀ s ∈ Set.Ioo a x, HasDerivAt f (e s) s := by
    intro s hs
    have hsI : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.le.trans hx.2⟩
    have h := (hDerivative s hsI).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le hx.2))
    simpa only [hEq s hsI] using h
  have hInt : IntervalIntegrable e volume a x :=
    (he.mono hSegment).intervalIntegrable_of_Icc hx.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hx.1 (hCont.mono hSegment) hAt hInt
  dsimp [densityTimePrimitive]
  linarith only [hFTC]

end ExtensionPrinciple.Proofs
