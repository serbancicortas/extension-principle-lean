import ExtensionPrinciple.Proofs.RadialCalculus

/-! Generic characteristic radius monotonicity from the imported primitive
radius laws and source signs. Source: latest TeX 58–117,379–415,487–488.
The geometry parameters only certify actual compact characteristic segments. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radius_outgoing_strictMonoOn_domain {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {u : ℝ}
    (hui : D.initial ≤ u) (huEnd : u < D.endpoint) :
    StrictMonoOn (F.r u) (Set.Icc u D.endpoint) := by
  have hPoints : ∀ v ∈ Set.Icc u D.endpoint, (u, v) ∈ D.points := by
    intro v hv
    cases hFuture : D.future
    · simp only [TriangleDomain.points, hFuture, Set.mem_setOf_eq]
      exact ⟨hui, hv.1, huEnd, hv.2⟩
    · simp only [TriangleDomain.points, hFuture, Set.mem_setOf_eq]
      exact ⟨hui, hv.1, huEnd.le, hv.2⟩
  have hCont : ContinuousOn (F.r u) (Set.Icc u D.endpoint) :=
    hSource.2.1.1.comp (continuousOn_const.prodMk continuousOn_id) hPoints
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (D := Set.Icc u D.endpoint) (f' := F.lambda u)
    (convex_Icc u D.endpoint) hCont ?_ ?_
  · intro v hv
    have hWithin := hSource.2.2.2.2.1 (u, v) (hPoints v (interior_subset hv))
    exact hWithin.mono (fun w hw => hPoints w (interior_subset hw))
  · intro v hv
    exact (hSource.2.2.1 (u, v) (hPoints v (interior_subset hv))).1

theorem source_radius_incoming_strictAntiOn_domain {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {a b v : ℝ}
    (hui : D.initial ≤ a) (hab : a ≤ b) (hbv : b ≤ v)
    (hvEnd : v ≤ D.endpoint) (hbEnd : b < D.endpoint) :
    StrictAntiOn (fun u => F.r u v) (Set.Icc a b) := by
  have hPoints : ∀ u ∈ Set.Icc a b, (u, v) ∈ D.points := by
    intro u hu
    cases hFuture : D.future
    · simp only [TriangleDomain.points, hFuture, Set.mem_setOf_eq]
      exact ⟨hui.trans hu.1, hu.2.trans hbv, lt_of_le_of_lt hu.2 hbEnd, hvEnd⟩
    · simp only [TriangleDomain.points, hFuture, Set.mem_setOf_eq]
      exact ⟨hui.trans hu.1, hu.2.trans hbv, (lt_of_le_of_lt hu.2 hbEnd).le, hvEnd⟩
  have hCont : ContinuousOn (fun u => F.r u v) (Set.Icc a b) :=
    hSource.2.1.1.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  refine strictAntiOn_of_hasDerivWithinAt_neg
    (D := Set.Icc a b) (f' := fun u => F.nu u v)
    (convex_Icc a b) hCont ?_ ?_
  · intro u hu
    have hWithin := hSource.2.2.2.1 (u, v) (hPoints u (interior_subset hu))
    exact hWithin.mono (fun w hw => hPoints w (interior_subset hw))
  · intro u hu
    exact (hSource.2.2.1 (u, v) (hPoints u (interior_subset hu))).2.1

end ExtensionPrinciple.Proofs
