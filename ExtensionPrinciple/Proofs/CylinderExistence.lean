import ExtensionPrinciple.Proofs.ReducedIdentities
import ExtensionPrinciple.Internal.CylinderChart

/-! Existence of positive-radius level points and finite cylinders.
The radius monotonicity and continuity are derived from the source solution;
this file adds no cylinder regularity or pointwise geometric assumptions.
Source: bounded-blueshift-extension.tex:433–438, 487–488. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Every positive radius below the terminal radius on an outgoing segment has
one and only one level point on that segment. -/
theorem source_radius_level_existsUnique {ui u b : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (hu0 : u < 0) (hb : 0 < b) (hb0 : b ≤ F.r u 0) :
    ∃! v : ℝ, v ∈ Set.Icc u 0 ∧ F.r u v = b := by
  have hContinuous := source_radius_continuousOn_vSegment hSource hui hu0
  have hAxisPoint : (u, u) ∈ (originalTriangle ui).points :=
    (originalTriangle_mem_iff ui (u, u)).mpr
      ⟨hui, le_rfl, hu0, le_of_lt hu0⟩
  have hCentre := hSource.2.1
  have hAxisRadius : F.r u u = 0 := (hCentre.2.2.2.1 u hAxisPoint).1
  have hLevelValue : b ∈ Set.Icc (F.r u u) (F.r u 0) := by
    rw [hAxisRadius]
    exact ⟨hb.le, hb0⟩
  have hImage := intermediate_value_Icc (le_of_lt hu0) hContinuous hLevelValue
  obtain ⟨v, hv, hRadius⟩ := hImage
  refine ⟨v, ⟨hv, hRadius⟩, ?_⟩
  intro w hw
  rcases hw with ⟨hw, hwRadius⟩
  have hStrict := radius_outgoing_strictMonoOn hSource hui hu0
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hltRadius := hStrict hw hv hlt
    linarith
  · have hgtRadius := hStrict hv hw hgt
    linarith

/-- Construct a concrete radius cylinder on the given compact outgoing
interval. Its boundary function is uniquely determined on the interval; its
values outside that interval are arbitrary and unused by `IsRadiusCylinder`. -/
theorem source_radius_cylinder_exists {ui a0 a1 b : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ a0) (ha01 : a0 < a1) (ha10 : a1 < 0)
    (hb : 0 < b) (hb1 : b ≤ F.r a1 0) :
    ∃ vb : ℝ → ℝ,
      Internal.IsRadiusCylinder (originalTriangle ui) F ⟨a0, a1, b, vb⟩ := by
  have hIncoming := radius_incoming_strictAntiOn hSource hui ha01.le ha10.le le_rfl ha10
  have hLevel : ∀ u ∈ Set.Icc a0 a1,
      ∃! v : ℝ, v ∈ Set.Icc u 0 ∧ F.r u v = b := by
    intro u hu
    have hui' : ui ≤ u := hui.trans hu.1
    have hu0 : u < 0 := lt_of_le_of_lt hu.2 ha10
    have hb0 : b ≤ F.r u 0 := by
      rcases lt_or_eq_of_le hu.2 with hlt | heq
      · have hRadiusOrder : F.r a1 0 < F.r u 0 :=
          hIncoming hu ⟨ha01.le, le_rfl⟩ hlt
        exact hb1.trans hRadiusOrder.le
      · simpa [heq] using hb1
    exact source_radius_level_existsUnique hSource hui' hu0 hb hb0
  let vb : ℝ → ℝ := fun u =>
    if hu : u ∈ Set.Icc a0 a1 then Classical.choose (hLevel u hu) else 0
  refine ⟨vb, ?_⟩
  refine ⟨ha01, hb, ?_⟩
  intro u hu
  have hChosen := Classical.choose_spec (hLevel u hu)
  have hu' : u ∈ Set.Icc a0 a1 := by change u ∈ Set.Icc a0 a1 at hu; exact hu
  have hBoundaryEq : vb u = Classical.choose (hLevel u hu) := by
    dsimp [vb]
    rw [dif_pos hu']
  have hVmem : vb u ∈ Set.Icc u 0 := by
    rw [hBoundaryEq]
    exact hChosen.1.1
  have hVradius : F.r u (vb u) = b := by
    rw [hBoundaryEq]
    exact hChosen.1.2
  have hAxisPoint : (u, u) ∈ (originalTriangle ui).points :=
    (originalTriangle_mem_iff ui (u, u)).mpr
      ⟨hui.trans hu.1, le_rfl, lt_of_le_of_lt hu.2 ha10, le_of_lt (lt_of_le_of_lt hu.2 ha10)⟩
  have hAxisRadius : F.r u u = 0 := (hSource.2.1.2.2.2.1 u hAxisPoint).1
  have hBelow : u < vb u := by
    by_contra hnot
    have heq : vb u = u := le_antisymm (not_lt.mp hnot) hVmem.1
    rw [heq, hAxisRadius] at hVradius
    linarith
  refine ⟨?_, hVradius⟩
  apply (originalTriangle_offAxis_mem_iff ui (u, vb u)).mpr
  exact ⟨hui.trans hu.1, hBelow, hVmem.2⟩

end ExtensionPrinciple.Proofs
