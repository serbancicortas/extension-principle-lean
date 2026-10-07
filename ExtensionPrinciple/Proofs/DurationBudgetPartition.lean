import ExtensionPrinciple.Proofs.BoundaryClockBudget
import ExtensionPrinciple.Proofs.BoundaryClockPartition
import ExtensionPrinciple.Internal.CylinderSelection

/-! Actual equal-boundary-measure intervals fit the source coordinate budget.
Latest TeX1893–1901. Clock levels, strict ordering and the final coordinate
bound are all produced internally on the same certified cylinder. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_fitsDurationBudget {ui ℓ Λ κ waiting H : ℝ}
    {F : NullFields} {C : Internal.RadiusCylinder} (N : ℕ)
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hWaiting : 0 ≤ waiting) (hH : 0 < H)
    (hBudget : waiting*C.radius + (N:ℝ)*H*C.radius/ℓ < C.a1-C.a0) :
    ∃ times : ℕ → ℝ, Internal.FitsDurationBudget F C ℓ waiting H N times := by
  let w := C.a0+waiting*C.radius
  have hAvailable := source_radiusCylinder_clock_budget N hSource hGeometry hC hWaiting hH hBudget
  have hw : w ∈ Set.Icc C.a0 C.a1 := ⟨hAvailable.1.1,hAvailable.1.2.le⟩
  have hσ : 0 < H*C.radius := mul_pos hH hC.2.1
  have hClockBudget : (N:ℝ)*(H*C.radius) ≤
      radiusCylinderBoundaryTime F C C.a1-radiusCylinderBoundaryTime F C w := by
    nlinarith only [hAvailable.2]
  obtain ⟨times,hZero,hLevels⟩ := radiusCylinder_boundaryClock_partition hSource hC hw hσ hClockBudget
  have hInside : ∀ k : ℕ, k ≤ N → times k ∈ Set.Icc C.a0 C.a1 := by
    intro k hk
    exact ⟨hw.1.trans (hLevels k hk).1.1,(hLevels k hk).1.2⟩
  have hClock := radiusCylinder_boundaryTime_calculus hSource hC
  have hSteps : ∀ k : ℕ, k < N → times k < times (k+1) ∧
      Internal.boundaryDuration F C (times k) (times (k+1)) = H*C.radius := by
    intro k hk
    have hkN := hk.le
    have hkNext : k+1 ≤ N := hk
    have hDifference : radiusCylinderBoundaryTime F C (times (k+1)) -
        radiusCylinderBoundaryTime F C (times k) = H*C.radius := by
      rw [(hLevels (k+1) hkNext).2,(hLevels k hkN).2]
      simp only [Nat.cast_add,Nat.cast_one]
      ring
    have hStrict : times k < times (k+1) := by
      by_contra hNot
      have hLe := hClock.2.2.monotoneOn (hInside (k+1) hkNext) (hInside k hkN)
        (le_of_not_gt hNot)
      have hPositive : 0 < radiusCylinderBoundaryTime F C (times (k+1)) -
          radiusCylinderBoundaryTime F C (times k) := hDifference.symm ▸ hσ
      exact (not_lt_of_ge (sub_nonpos.mpr hLe)) hPositive
    exact ⟨hStrict,(radiusCylinder_boundaryDuration_eq_time_difference hSource hC
      (hInside k hkN) (hInside (k+1) hkNext) hStrict.le).trans hDifference⟩
  have hLast := hLevels N le_rfl
  have hLower := source_radiusCylinder_boundaryDuration_lower_bound hSource hGeometry hC
    hw (hInside N le_rfl) hLast.1.1
  rw [radiusCylinder_boundaryDuration_eq_time_difference hSource hC
    hw (hInside N le_rfl) hLast.1.1,hLast.2] at hLower
  have hℓ : 0 < ℓ := hGeometry.1
  have hCoordinate : times N ≤ w+(N:ℝ)*H*C.radius/ℓ := by
    have hDiv : times N-w ≤ (N:ℝ)*H*C.radius/ℓ :=
      (le_div_iff₀ hℓ).2 (by nlinarith only [hLower])
    linarith only [hDiv]
  have hFinal : times N < C.a1 := by
    dsimp [w] at hCoordinate
    linarith only [hCoordinate,hBudget]
  exact ⟨times,hBudget,hZero,hInside,hSteps,hCoordinate,hFinal⟩

end ExtensionPrinciple.Proofs
