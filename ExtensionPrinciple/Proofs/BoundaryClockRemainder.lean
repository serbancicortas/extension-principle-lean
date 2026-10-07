import ExtensionPrinciple.Proofs.BoundaryClockPartition
import ExtensionPrinciple.Proofs.BoundaryTimeDuration
import Mathlib.Algebra.Order.Floor.Semifield

/-! A finite actual boundary-clock partition up to an arbitrary endpoint,
with one final interval of duration less than the prescribed step. Latest
source: TeX 1795–1819. The equally spaced labels are supplied by the accepted
clock-level partition producer. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Partition the actual boundary clock from `w` through `x` into full steps
of size `σ` and a final remainder shorter than one step. -/
theorem radiusCylinder_boundary_clock_remainder_partition
    {D : TriangleDomain} {F : NullFields} {C : Internal.RadiusCylinder}
    {w x σ : ℝ}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hw : Set.Icc C.a0 C.a1 w) (hx : Set.Icc C.a0 C.a1 x)
    (hwx : w ≤ x) (hσ : 0 < σ) :
    ∃ n : ℕ, ∃ times : ℕ → ℝ,
      times 0 = w ∧
      (∀ k, k ≤ n →
        times k ∈ Set.Icc w x ∧
          radiusCylinderBoundaryTime F C (times k) =
            radiusCylinderBoundaryTime F C w + (k : ℝ) * σ) ∧
      (∀ k, k < n →
        times k < times (k+1) ∧
          Internal.boundaryDuration F C (times k) (times (k+1)) = σ) ∧
      times n ≤ x ∧
      0 ≤ Internal.boundaryDuration F C (times n) x ∧
      Internal.boundaryDuration F C (times n) x < σ ∧
      (n : ℝ) * σ ≤
        radiusCylinderBoundaryTime F C x - radiusCylinderBoundaryTime F C w ∧
      radiusCylinderBoundaryTime F C x - radiusCylinderBoundaryTime F C w <
        ((n : ℝ) + 1) * σ := by
  let τ := radiusCylinderBoundaryTime F C
  let Δ := τ x - τ w
  let n : ℕ := Nat.floor (Δ / σ)
  have hClock := radiusCylinder_boundaryTime_calculus hSource hC
  have hClockMono := hClock.2.2.monotoneOn
  have hΔNonneg : 0 ≤ Δ := by
    dsimp [Δ, τ]
    exact sub_nonneg.mpr (hClockMono hw hx hwx)
  have hRatioNonneg : 0 ≤ Δ / σ := div_nonneg hΔNonneg hσ.le
  have hFloorLower : (n : ℝ) ≤ Δ / σ := by
    dsimp [n]
    exact Nat.floor_le hRatioNonneg
  have hFloorUpper : Δ / σ < (n : ℝ) + 1 := by
    dsimp [n]
    exact Nat.lt_floor_add_one _
  have hStepBudget : (n : ℝ) * σ ≤ Δ := by
    calc
      (n : ℝ) * σ ≤ (Δ / σ) * σ :=
        mul_le_mul_of_nonneg_right hFloorLower hσ.le
      _ = Δ := by field_simp [ne_of_gt hσ]
  have hStepStrict : Δ < (n : ℝ) * σ + σ := by
    have hFloorUpper' := mul_lt_mul_of_pos_right hFloorUpper hσ
    calc
      Δ = (Δ / σ) * σ := by field_simp [ne_of_gt hσ]
      _ < ((n : ℝ) + 1) * σ := hFloorUpper'
      _ = (n : ℝ) * σ + σ := by ring
  have hEnd : C.a1 ∈ Set.Icc C.a0 C.a1 := ⟨hC.1.le, le_rfl⟩
  have hTauEnd : τ x ≤ τ C.a1 := hClockMono hx hEnd hx.2
  have hBudget : (n : ℝ) * σ ≤ τ C.a1 - τ w := by
    exact hStepBudget.trans (sub_le_sub_right hTauEnd (τ w))
  obtain ⟨times, hZero, hLevels⟩ :=
    radiusCylinder_boundaryClock_partition hSource hC hw hσ hBudget
  have hTimesCylinder : ∀ k, k ≤ n → times k ∈ Set.Icc C.a0 C.a1 := by
    intro k hk
    have h := (hLevels k hk).1
    exact ⟨hw.1.trans h.1, h.2⟩
  have hTimesLeX : ∀ k, k ≤ n → times k ≤ x := by
    intro k hk
    have hLevel := (hLevels k hk).2
    have hIndexBudget : (k : ℝ) * σ ≤ (n : ℝ) * σ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hσ.le
    have hStepBudget' : (n : ℝ) * σ ≤ τ x - τ w := by
      simpa only [Δ] using hStepBudget
    have hTauBound : τ (times k) ≤ τ x := by
      calc
        τ (times k) = τ w + (k : ℝ) * σ := hLevel
        _ ≤ τ w + (n : ℝ) * σ := by linarith only [hIndexBudget]
        _ ≤ τ x := by linarith only [hStepBudget']
    by_contra hNot
    have hLt : x < times k := lt_of_not_ge hNot
    have hStrict := hClock.2.2 (hx) (hTimesCylinder k hk) hLt
    exact (not_lt_of_ge hTauBound) hStrict
  have hLevelsToX : ∀ k, k ≤ n →
      times k ∈ Set.Icc w x ∧ τ (times k) = τ w + (k : ℝ) * σ := by
    intro k hk
    exact ⟨⟨(hLevels k hk).1.1, hTimesLeX k hk⟩, (hLevels k hk).2⟩
  have hStepLabels : ∀ k, k < n →
      times k < times (k+1) ∧
        Internal.boundaryDuration F C (times k) (times (k+1)) = σ := by
    intro k hk
    have hkN : k+1 ≤ n := Nat.succ_le_of_lt hk
    have hLevelK := (hLevels k hk.le).2
    have hLevelNext := (hLevels (k+1) hkN).2
    have hTimeK := hTimesCylinder k hk.le
    have hTimeNext := hTimesCylinder (k+1) hkN
    have hClockDifference : τ (times (k+1)) - τ (times k) = σ := by
      change radiusCylinderBoundaryTime F C (times (k+1)) -
        radiusCylinderBoundaryTime F C (times k) = σ
      rw [hLevelNext, hLevelK]
      push_cast
      ring
    have hStrict : times k < times (k+1) := by
      by_contra hNot
      have hReverse := hClockMono hTimeNext hTimeK (le_of_not_gt hNot)
      have hPositive : 0 < τ (times (k+1)) - τ (times k) := by
        rw [hClockDifference]
        exact hσ
      linarith only [hReverse, hPositive]
    have hDuration := radiusCylinder_boundaryDuration_eq_time_difference
      hSource hC hTimeK hTimeNext hStrict.le
    exact ⟨hStrict, hDuration.trans hClockDifference⟩
  have hLastLevel := (hLevels n le_rfl).2
  have hLastInC := hTimesCylinder n le_rfl
  have hLastLeX := hTimesLeX n le_rfl
  have hRemainderEq := radiusCylinder_boundaryDuration_eq_time_difference
    hSource hC hLastInC hx hLastLeX
  have hRemainderNonneg : 0 ≤ Internal.boundaryDuration F C (times n) x := by
    rw [hRemainderEq]
    exact sub_nonneg.mpr (hClockMono hLastInC hx hLastLeX)
  have hRemainderLt : Internal.boundaryDuration F C (times n) x < σ := by
    rw [hRemainderEq]
    dsimp [Δ, τ] at hStepStrict hLastLevel ⊢
    nlinarith only [hStepStrict, hLastLevel]
  refine ⟨n, times, hZero, hLevelsToX, hStepLabels, hLastLeX,
    hRemainderNonneg, hRemainderLt, ?_, ?_⟩
  · simpa only [Δ, τ] using hStepBudget
  · have hNormalize : ((n : ℝ) + 1) * σ = (n : ℝ) * σ + σ := by ring
    rw [hNormalize]
    simpa only [Δ, τ] using hStepStrict

end ExtensionPrinciple.Proofs
