import ExtensionPrinciple.Proofs.CylinderExistence

/-! P06: the actual radial interval used for cubic interpolation.
Sole latest TeX765–780. Its level point is obtained from the proved source
radius-level theorem; no radius chart or boundary curve is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Every strictly smaller positive radius determines an actual nondegenerate
subsegment ending at the specified source point, with certified radius bounds. -/
theorem source_positive_radial_subsegment {ui b : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    {p : Point} (hp : p ∈ (originalTriangle ui).offAxis)
    (hb : 0 < b) (hbR : b < F.r p.1 p.2) :
    ∃ v0 : ℝ, p.1 < v0 ∧ v0 < p.2 ∧ F.r p.1 v0 = b ∧
      ∀ v ∈ Set.Icc v0 p.2,
        (p.1,v) ∈ (originalTriangle ui).offAxis ∧
        b ≤ F.r p.1 v ∧ F.r p.1 v ≤ F.r p.1 p.2 := by
  rcases (originalTriangle_offAxis_mem_iff ui p).mp hp with ⟨hui,huv,hv0⟩
  have hu0 : p.1 < 0 := lt_of_lt_of_le huv hv0
  have hMono := radius_outgoing_strictMonoOn hSource hui hu0
  have hpSlice : p.2 ∈ Set.Icc p.1 0 := ⟨huv.le,hv0⟩
  have hZeroSlice : (0 : ℝ) ∈ Set.Icc p.1 0 := ⟨hu0.le,le_rfl⟩
  have hTop := hMono.monotoneOn hpSlice hZeroSlice hv0
  obtain ⟨v0,hLevel,_⟩ := source_radius_level_existsUnique hSource hui hu0 hb
    (hbR.le.trans hTop)
  have hV0Lt : v0 < p.2 := by
    by_contra hNot
    have hOrder : p.2 ≤ v0 := not_lt.mp hNot
    have hBound := hMono.monotoneOn hpSlice hLevel.1 hOrder
    rw [hLevel.2] at hBound
    exact (not_le_of_gt hbR) hBound
  have hAxis : F.r p.1 p.1 = 0 :=
    (hSource.2.1.2.2.2.1 p.1 ((originalTriangle_mem_iff ui (p.1,p.1)).mpr
      ⟨hui,le_rfl,hu0,hu0.le⟩)).1
  have hV0Pos : p.1 < v0 := by
    by_contra hNot
    have hEq : v0 = p.1 := le_antisymm (not_lt.mp hNot) hLevel.1.1
    have hLevelZero := hLevel.2
    rw [hEq,hAxis] at hLevelZero
    linarith only [hb,hLevelZero]
  refine ⟨v0,hV0Pos,hV0Lt,hLevel.2,?_⟩
  intro v hv
  have hUV : p.1 < v := hV0Pos.trans_le hv.1
  have hV0 : v ≤ 0 := hv.2.trans hv0
  have hSlice : v ∈ Set.Icc p.1 0 := ⟨hUV.le,hV0⟩
  have hLower := hMono.monotoneOn hLevel.1 hSlice hv.1
  rw [hLevel.2] at hLower
  exact ⟨(originalTriangle_offAxis_mem_iff ui (p.1,v)).mpr ⟨hui,hUV,hV0⟩,
    hLower,hMono.monotoneOn hSlice hpSlice hv.2⟩

end ExtensionPrinciple.Proofs
