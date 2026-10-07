import ExtensionPrinciple.Proofs.CylinderDuration
import ExtensionPrinciple.Proofs.CylinderRayComparison

/-! Cylinder arrival from proved pointwise geometry and duration comparison.
Latest TeX 493–505: every estimate here is internal, not a source premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem pointwiseGeometry_cylinder_arrival {ui ℓ Λ κ : ℝ}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    {u0 : ℝ} (hu0 : u0 ∈ Set.Icc C.a0 C.a1)
    (hBudget : (Λ / ℓ) * C.radius ≤ Internal.boundaryDuration F C u0 C.a1) :
    C.boundary u0 ∈ Set.Icc u0 C.a1 ∧
      Internal.boundaryDuration F C u0 (C.boundary u0) ≤ (Λ / ℓ) * C.radius := by
  have hUpper : ∀ u ∈ Set.Icc C.a0 C.a1, F.lambda u (C.boundary u) ≤ Λ := by
    intro u hu
    exact (hG.2.2.2.1 _ (hC.2.2 u hu).1.1).2.1
  have hWidth : ∀ u ∈ Set.Icc C.a0 C.a1,
      C.boundary u - u ≤ C.radius / ℓ := by
    intro u hu
    apply (le_div_iff₀ hG.1).mpr
    simpa only [mul_comm] using
      pointwiseGeometry_cylinder_radial_width_bound hSource hG hC hu
  have hScale : Λ * (C.radius / ℓ) = (Λ / ℓ) * C.radius := by ring
  have hArrived : C.boundary u0 ≤ C.a1 := by
    by_contra hNot
    have hLate : C.a1 < C.boundary u0 := not_le.mp hNot
    have hDur := radiusCylinder_boundaryDuration_le_lapse_mul hSource hC hUpper
      hu0 ⟨hC.1.le, le_rfl⟩ hu0.2
    have hStrict : Λ * (C.boundary C.a1 - C.boundary u0) <
        Λ * (C.boundary C.a1 - C.a1) :=
      mul_lt_mul_of_pos_left (sub_lt_sub_left hLate _) hG.2.1
    have hBound := mul_le_mul_of_nonneg_left
      (hWidth C.a1 ⟨hC.1.le, le_rfl⟩) hG.2.1.le
    rw [hScale] at hBound
    exact (not_lt_of_ge hBudget) ((hDur.trans_lt hStrict).trans_le hBound)
  have hBelow : u0 ≤ C.boundary u0 := (hC.2.2 u0 hu0).1.2.le
  have hv0 : C.boundary u0 ∈ Set.Icc C.a0 C.a1 :=
    ⟨hu0.1.trans hBelow, hArrived⟩
  refine ⟨⟨hBelow, hArrived⟩, ?_⟩
  have hDur := radiusCylinder_boundaryDuration_le_lapse_mul hSource hC hUpper hu0 hv0 hBelow
  have hBound := mul_le_mul_of_nonneg_left (hWidth (C.boundary u0) hv0) hG.2.1.le
  rw [hScale] at hBound
  exact hDur.trans hBound

end ExtensionPrinciple.Proofs
