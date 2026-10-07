import ExtensionPrinciple.Proofs.GenericLambdaMonotonicity
import ExtensionPrinciple.Proofs.CylinderChartNormalization

/-! Incoming radius rates on rays that entered the actual outer boundary,
source TeX831–893,1199–1211. RayGeometry is the already proved P03 predecessor;
no bound is asserted on the artificial earlier-label extension. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The normalized incoming radius rate is positive and at most one, and the
P03 ray comparison gives its reciprocal lower bound on an entered ray. -/
theorem radiusCylinder_enteredRay_rate_bounds {D : TriangleDomain} {F : NullFields}
    {C : Internal.RadiusCylinder} {K u0 u : ℝ}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hRay : Internal.RayGeometry F C K)
    (hu0 : u0 ∈ Set.Icc C.a0 C.a1)
    (hu : u ∈ Set.Icc u0 (min C.a1 (C.boundary u0))) :
    0 < radiusCylinderIncomingRate F C u (C.boundary u0) ∧
    radiusCylinderIncomingRate F C u (C.boundary u0) ≤ 1 ∧
    1 ≤ K * radiusCylinderIncomingRate F C u (C.boundary u0) := by
  have hP := (hC.2.2 u0 hu0).1
  have hStart : D.initial ≤ u0 := hP.1.1
  have hVEnd : C.boundary u0 ≤ D.endpoint := by
    have hp := hP.1
    cases hFuture : D.future <;>
      simp only [TriangleDomain.points,hFuture,Set.mem_setOf_eq] at hp <;>
      exact hp.2.2.2
  have hUEnd : u < D.endpoint := by
    have hEndP := (hC.2.2 C.a1 ⟨hC.1.le,le_rfl⟩).1
    have hEndV : C.boundary C.a1 ≤ D.endpoint := by
      have hp := hEndP.1
      cases hFuture : D.future <;>
        simp only [TriangleDomain.points,hFuture,Set.mem_setOf_eq] at hp <;>
        exact hp.2.2.2
    exact lt_of_le_of_lt (hu.2.trans (min_le_left _ _)) (hEndP.2.trans_le hEndV)
  have huv : u ≤ C.boundary u0 := hu.2.trans (min_le_right _ _)
  have hPoint : (u,C.boundary u0) ∈ D.points := by
    cases hFuture : D.future <;> simp only [TriangleDomain.points,hFuture,Set.mem_setOf_eq]
    · exact ⟨hStart.trans hu.1,huv,hUEnd,hVEnd⟩
    · exact ⟨hStart.trans hu.1,huv,hUEnd.le,hVEnd⟩
  have hPositive := (hSource.2.2.1 _ hPoint).1
  have hEntryPositive := (hSource.2.2.1 _ hP.1).1
  have hMono := source_lambda_incoming_antitoneOn_domain hSource hStart hu.1 huv hVEnd hUEnd
  have hLe := hMono ⟨le_rfl,hu.1⟩ ⟨hu.1,le_rfl⟩ hu.1
  have hCompare := hRay.1 u0 hu0 u hu
  have hDensity := (radiusCylinder_chart_boundary_normalization hSource hC).2.2 u0 hu0
  dsimp [radiusCylinderIncomingRate]
  rw [hDensity.2.1]
  refine ⟨div_pos hPositive hEntryPositive, (div_le_one hEntryPositive).mpr hLe, ?_⟩
  have hMul : F.lambda u0 (C.boundary u0) ≤ K * F.lambda u (C.boundary u0) :=
    (div_le_iff₀ hPositive).mp hCompare
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hEntryPositive).mpr (by simpa only [one_mul] using hMul)

end ExtensionPrinciple.Proofs
