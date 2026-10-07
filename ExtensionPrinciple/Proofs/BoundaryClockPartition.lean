import ExtensionPrinciple.Proofs.BoundaryTimeLevel

/-! A finite sequence of actual boundary labels realizes prescribed equally
spaced clock levels. Each level is selected by the proved source clock IVT;
levels are clamped beyond the requested finite range. Source: latest TeX
lines 1893–1901, where boundary-measure intervals are partitioned. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Every finite clock level in the available duration has an actual unique
boundary label; the returned sequence realizes all requested levels. -/
theorem radiusCylinder_boundaryClock_partition
    {D : TriangleDomain} {F : NullFields} {C : Internal.RadiusCylinder}
    {w σ : ℝ} {N : ℕ}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hw : w ∈ Set.Icc C.a0 C.a1) (hσ : 0 < σ)
    (hBudget : (N : ℝ) * σ ≤
      radiusCylinderBoundaryTime F C C.a1 - radiusCylinderBoundaryTime F C w) :
    ∃ times : ℕ → ℝ,
      times 0 = w ∧
      ∀ k, k ≤ N →
        times k ∈ Set.Icc w C.a1 ∧
          radiusCylinderBoundaryTime F C (times k) =
            radiusCylinderBoundaryTime F C w + (k : ℝ) * σ := by
  let τ := radiusCylinderBoundaryTime F C
  have hAw : w ∈ Set.Icc C.a0 C.a1 := hw
  have hA1 : C.a1 ∈ Set.Icc C.a0 C.a1 := ⟨hC.1.le, le_rfl⟩
  have hSub : Set.Icc w C.a1 ⊆ Set.Icc C.a0 C.a1 := by
    intro x hx
    exact ⟨hw.1.trans hx.1, hx.2⟩
  have hLevels : ∀ n : ℕ,
      ∃ t : ℝ, t ∈ Set.Icc w C.a1 ∧
        τ t = τ w + ((min n N : ℕ) : ℝ) * σ := by
    intro n
    let q := τ w + ((min n N : ℕ) : ℝ) * σ
    have hMinLe : min n N ≤ N := Nat.min_le_right n N
    have hShiftNonneg : 0 ≤ ((min n N : ℕ) : ℝ) * σ :=
      mul_nonneg (Nat.cast_nonneg _) hσ.le
    have hQLower : τ w ≤ q := by
      dsimp [q]
      exact le_add_of_nonneg_right hShiftNonneg
    have hShiftLe : ((min n N : ℕ) : ℝ) * σ ≤ (N : ℝ) * σ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hMinLe) hσ.le
    have hQUpper : q ≤ τ C.a1 := by
      dsimp [q]
      calc
        τ w + ((min n N : ℕ) : ℝ) * σ ≤ τ w + (N : ℝ) * σ :=
          add_le_add_right hShiftLe _
        _ ≤ τ C.a1 := by linarith only [hBudget]
    obtain ⟨t, ht, _⟩ :=
      radiusCylinder_boundaryTime_level_existsUnique hSource hC hw hA1 hw.2
        hQLower hQUpper
    exact ⟨t, ht.1, by simpa [τ, q] using ht.2⟩
  let times : ℕ → ℝ := fun n => Classical.choose (hLevels n)
  have hTimes : ∀ n : ℕ,
      times n ∈ Set.Icc w C.a1 ∧
        τ (times n) = τ w + ((min n N : ℕ) : ℝ) * σ := by
    intro n
    exact Classical.choose_spec (hLevels n)
  have hClock := radiusCylinder_boundaryTime_calculus hSource hC
  have hZero : times 0 = w := by
    have hSpec := hTimes 0
    have hLevelZero : τ (times 0) = τ w := by
      simpa [τ] using hSpec.2
    dsimp [τ] at hLevelZero
    have hTimesOuter : times 0 ∈ Set.Icc C.a0 C.a1 := hSub hSpec.1
    by_contra hNe
    rcases lt_or_gt_of_ne hNe with hlt | hgt
    · have hStrict := hClock.2.2 hTimesOuter hAw hlt
      rw [hLevelZero] at hStrict
      exact (lt_irrefl (τ w)) hStrict
    · have hStrict := hClock.2.2 hAw hTimesOuter hgt
      rw [hLevelZero] at hStrict
      exact (lt_irrefl (τ w)) hStrict
  refine ⟨times, hZero, ?_⟩
  intro k hk
  have hSpec := hTimes k
  have hMin : min k N = k := Nat.min_eq_left hk
  refine ⟨hSpec.1, ?_⟩
  simpa only [hMin] using hSpec.2

end ExtensionPrinciple.Proofs
