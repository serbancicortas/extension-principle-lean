import ExtensionPrinciple.Proofs.RadialCalculus

/-! Nondegeneracy of actual off-axis characteristic slices for the P07
boundary derivative bridge, sourceTeX58–117,801–818. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The incoming slice has unique one-dimensional derivatives even at its
initial endpoint; the proof uses a genuine nondegenerate contained interval. -/
theorem offAxis_uSlice_uniqueDiffWithinAt {D : TriangleDomain} {p : Point}
    (hp : p ∈ D.offAxis) : UniqueDiffWithinAt ℝ (D.uSlice p.2) p.1 := by
  have hInitial : D.initial ≤ p.1 := hp.1.1
  have hUV : p.1 < p.2 := hp.2
  have hVEnd : p.2 ≤ D.endpoint := by
    have hPoints := hp.1
    cases hFuture : D.future <;>
      simp only [TriangleDomain.points,hFuture,Set.mem_setOf_eq] at hPoints
    · exact hPoints.2.2.2
    · exact hPoints.2.2.2
  let m := (p.1+p.2)/2
  have hum : p.1 < m := by dsimp [m]; linarith only [hUV]
  have hmv : m < p.2 := by dsimp [m]; linarith only [hUV]
  have hSub : Set.Icc D.initial m ⊆ D.uSlice p.2 := by
    intro u hu
    have huEnd : u < D.endpoint := lt_of_le_of_lt hu.2 (lt_of_lt_of_le hmv hVEnd)
    cases hFuture : D.future
    · simp only [TriangleDomain.uSlice,TriangleDomain.points,hFuture,Set.mem_setOf_eq]
      exact ⟨hu.1,hu.2.trans hmv.le,huEnd,hVEnd⟩
    · simp only [TriangleDomain.uSlice,TriangleDomain.points,hFuture,Set.mem_setOf_eq]
      exact ⟨hu.1,hu.2.trans hmv.le,huEnd.le,hVEnd⟩
  exact ((uniqueDiffOn_Icc (lt_of_le_of_lt hInitial hum)).uniqueDiffWithinAt
    ⟨hInitial,hum.le⟩).mono hSub

end ExtensionPrinciple.Proofs
