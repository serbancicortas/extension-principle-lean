import ExtensionPrinciple.Proofs.BoundaryTimeDuration
import ExtensionPrinciple.Internal.CylinderSelection

/-! The equal-duration partition has exact arithmetic boundary-clock levels.
Source: latest TeX 1795–1801 and 1893–1901. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- On a cylinder budgeted by equal boundary-duration steps, the clock level
at index `k` is exactly `k` steps after its initial level. -/
theorem fitsDurationBudget_clock_levels
    {D : TriangleDomain} {F : NullFields} {C : Internal.RadiusCylinder}
    {ℓ waiting H : ℝ} {N : ℕ} {times : ℕ → ℝ}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hFits : Internal.FitsDurationBudget F C ℓ waiting H N times) :
    ∀ k : ℕ, k ≤ N →
      times 0 ≤ times k ∧
      radiusCylinderBoundaryTime F C (times k) =
        radiusCylinderBoundaryTime F C (times 0) + (k : ℝ)*H*C.radius := by
  have hInside : ∀ k : ℕ, k ≤ N → times k ∈ Set.Icc C.a0 C.a1 := hFits.2.2.1
  have hStep : ∀ k : ℕ, k < N →
      times k < times (k+1) ∧
      radiusCylinderBoundaryTime F C (times (k+1)) =
        radiusCylinderBoundaryTime F C (times k)+H*C.radius := by
    intro k hk
    have hBudgetStep := hFits.2.2.2.1 k hk
    have hDuration := hBudgetStep.2
    have hClock := radiusCylinder_boundaryDuration_eq_time_difference hSource hC
      (hInside k hk.le) (hInside (k+1) hk) hBudgetStep.1.le
    rw [hClock] at hDuration
    refine ⟨hBudgetStep.1,?_⟩
    linarith
  have hResult : ∀ k : ℕ, k ≤ N →
      times 0 ≤ times k ∧
      radiusCylinderBoundaryTime F C (times k) =
        radiusCylinderBoundaryTime F C (times 0) + (k : ℝ)*H*C.radius := by
    intro k
    induction k with
    | zero =>
        intro _
        constructor
        · exact le_rfl
        · simp
    | succ k ih =>
        intro hk
        have hklt : k < N := Nat.lt_of_succ_le hk
        have hPrev := ih hklt.le
        have hNext := hStep k hklt
        constructor
        · exact hPrev.1.trans hNext.1.le
        · calc
            radiusCylinderBoundaryTime F C (times (k+1)) =
                radiusCylinderBoundaryTime F C (times k)+H*C.radius := hNext.2
            _ = radiusCylinderBoundaryTime F C (times 0)+(k : ℝ)*H*C.radius+H*C.radius := by
              rw [hPrev.2]
            _ = radiusCylinderBoundaryTime F C (times 0)+((k+1 : ℕ) : ℝ)*H*C.radius := by
              simp only [Nat.cast_succ]
              ring
  exact hResult

end ExtensionPrinciple.Proofs
