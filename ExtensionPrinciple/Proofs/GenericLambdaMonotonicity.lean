import ExtensionPrinciple.Proofs.GenericRadiusMonotonicity

/-! Incoming lapse monotonicity needed by the P07 entered-ray chart bounds,
sourceTeX58–117,831–893. The primitive lambda law stays an explicit source input. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Along an actual compact incoming characteristic, lambda is nonincreasing,
including the axis endpoint by continuity. -/
theorem source_lambda_incoming_antitoneOn_domain {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {a b v : ℝ}
    (hui : D.initial ≤ a) (hab : a ≤ b) (hbv : b ≤ v)
    (hvEnd : v ≤ D.endpoint) (hbEnd : b < D.endpoint) :
    AntitoneOn (fun u => F.lambda u v) (Set.Icc a b) := by
  have hPoints : ∀ u ∈ Set.Icc a b, (u,v) ∈ D.points := by
    intro u hu
    cases hFuture : D.future
    · simp only [TriangleDomain.points,hFuture,Set.mem_setOf_eq]
      exact ⟨hui.trans hu.1,hu.2.trans hbv,lt_of_le_of_lt hu.2 hbEnd,hvEnd⟩
    · simp only [TriangleDomain.points,hFuture,Set.mem_setOf_eq]
      exact ⟨hui.trans hu.1,hu.2.trans hbv,(lt_of_le_of_lt hu.2 hbEnd).le,hvEnd⟩
  have hCont : ContinuousOn (fun u => F.lambda u v) (Set.Icc a b) :=
    hSource.1.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  rcases hSource.2.2.2 with ⟨_,_,_,_,hLambdaU,_,_,_,_,_⟩
  refine antitoneOn_of_hasDerivWithinAt_nonpos (D := Set.Icc a b)
    (f' := fun u => focusingCoefficient F u v) (convex_Icc a b) hCont ?_ ?_
  · intro u hu
    have huI : u ∈ Set.Icc a b := interior_subset hu
    have huInt : u ∈ Set.Ioo a b := by simpa only [interior_Icc] using hu
    have hOff : (u,v) ∈ D.offAxis := ⟨hPoints u huI,lt_of_lt_of_le huInt.2 hbv⟩
    exact (hLambdaU (u,v) hOff).mono (fun w hw => hPoints w (interior_subset hw))
  · intro u hu
    have huI : u ∈ Set.Icc a b := interior_subset hu
    have huInt : u ∈ Set.Ioo a b := by simpa only [interior_Icc] using hu
    have hOff : (u,v) ∈ D.offAxis := ⟨hPoints u huI,lt_of_lt_of_le huInt.2 hbv⟩
    have hSigns := hSource.2.2.1 (u,v) hOff.1
    have hR := hSource.2.1.2.2.2.2 (u,v) hOff
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hSigns.2.2.1 hSigns.1.le) hSigns.2.1.le)
      (mul_nonneg (sub_nonneg.mpr hSigns.2.2.2.le) hR.le)

end ExtensionPrinciple.Proofs
