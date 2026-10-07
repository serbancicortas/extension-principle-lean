import ExtensionPrinciple.Proofs.BadPointLargerRadius

/-! Exterior smallness includes the equality-radius locus, latest TeX1854–1858.
Terminal-face exclusion is supplied by internally proved late cone smallness;
strict radial persistence then contradicts the certified supremum. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusEnvelope_exterior_smallness {ui ε late u t v : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) (hε : 0 < ε) (hLate : ui ≤ late)
    (hBad : Internal.ArbitrarilyLateBadPoints ui F ε)
    (hCone : ∀ s ∈ Set.Ico late 0, mu F s 0 ≤ ε)
    (hu : u ∈ Set.Ico late 0) (hp : (t,v) ∈ (originalTriangle ui).points)
    (hut : u ≤ t) (hExterior : Internal.radiusEnvelope ui F ε u ≤ F.r t v) :
    mu F t v ≤ ε := by
  by_contra hNot
  have hExcess : ε < mu F t v := lt_of_not_ge hNot
  obtain ⟨huit,htv,ht0,hv0⟩ := (originalTriangle_mem_iff ui (t,v)).mp hp
  have hv : v < 0 := by
    by_contra hNotV
    have hEq : v = 0 := le_antisymm hv0 (le_of_not_gt hNotV)
    rw [hEq] at hExcess
    exact (not_lt_of_ge (hCone t ⟨hu.1.trans hut,ht0⟩)) hExcess
  obtain ⟨w,_,_,hp',hExcess',hLarger⟩ :=
    source_bad_point_larger_radius hOriginal hp hv hExcess
  obtain ⟨_,hBdd,_,_⟩ := source_radiusEnvelope_positive_bounded
    hOriginal hε ⟨hLate.trans hu.1,hu.2⟩ hBad
  have hMember : F.r t w ∈ Internal.badRadii ui F ε u :=
    ⟨t,w,hp',hut,hExcess',rfl⟩
  have hUpper := le_csSup hBdd hMember
  exact (not_lt_of_ge hUpper) (hExterior.trans_lt hLarger)

end ExtensionPrinciple.Proofs
