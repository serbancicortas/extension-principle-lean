import ExtensionPrinciple.Proofs.BoundaryDurationLower

/-! The coordinate duration budget supplies an actual boundary-clock budget.
Latest TeX1893–1901. All lapse and integral bounds come from source geometry. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_clock_budget {ui ℓ Λ κ waiting H : ℝ}
    {F : NullFields} {C : Internal.RadiusCylinder} (N : ℕ)
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hWaiting : 0 ≤ waiting) (hH : 0 < H)
    (hBudget : waiting*C.radius + (N:ℝ)*H*C.radius/ℓ < C.a1-C.a0) :
    let w := C.a0+waiting*C.radius
    w ∈ Set.Ico C.a0 C.a1 ∧
      radiusCylinderBoundaryTime F C w + (N:ℝ)*H*C.radius <
        radiusCylinderBoundaryTime F C C.a1 := by
  let w := C.a0+waiting*C.radius
  have hℓ : 0 < ℓ := hGeometry.1
  have hWait : 0 ≤ waiting*C.radius := mul_nonneg hWaiting hC.2.1.le
  have hExtra : 0 ≤ (N:ℝ)*H*C.radius/ℓ :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hH.le) hC.2.1.le) hℓ.le
  have hw : w ∈ Set.Ico C.a0 C.a1 := by
    dsimp [w]
    constructor
    · exact le_add_of_nonneg_right hWait
    · linarith only [hBudget,hExtra]
  have hRest : (N:ℝ)*H*C.radius/ℓ < C.a1-w := by
    dsimp [w]
    linarith only [hBudget]
  have hScaled := (div_lt_iff₀ hℓ).mp hRest
  have hLower := source_radiusCylinder_boundaryDuration_lower_bound
    hSource hGeometry hC ⟨hw.1,hw.2.le⟩ ⟨hC.1.le,le_rfl⟩ hw.2.le
  have hClock := radiusCylinder_boundaryDuration_eq_time_difference hSource hC
    ⟨hw.1,hw.2.le⟩ ⟨hC.1.le,le_rfl⟩ hw.2.le
  rw [hClock] at hLower
  refine ⟨hw,?_⟩
  nlinarith only [hScaled,hLower]

end ExtensionPrinciple.Proofs
