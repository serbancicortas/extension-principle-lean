import ExtensionPrinciple.Proofs.GenericJointCalculus
import ExtensionPrinciple.Proofs.GenericRadiusMonotonicity
import ExtensionPrinciple.Internal.CylinderChart
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-! Interior radius-cylinder differentiation, latest TeX lines 487–492.
The level curve is identified with the local implicit branch by proved
strict radius monotonicity, without assuming boundary continuity. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

private theorem cylinder_offAxis_bounds {D : TriangleDomain} {p : Point}
    (hp : p ∈ D.offAxis) :
    D.initial ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ D.endpoint := by
  refine ⟨hp.1.1, hp.2, ?_⟩
  rcases D with ⟨a, b, future⟩
  cases future <;> exact hp.1.2.2.2

theorem radiusCylinder_boundary_point_strictInterior {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) {u : ℝ}
    (hu : u ∈ Set.Ioo C.a0 C.a1) :
    D.initial < u ∧ u < C.boundary u ∧ C.boundary u < D.endpoint := by
  have hStart := hC.2.2 C.a0 ⟨le_rfl, hC.1.le⟩
  have hEnd := hC.2.2 C.a1 ⟨hC.1.le, le_rfl⟩
  have hAt := hC.2.2 u ⟨hu.1.le, hu.2.le⟩
  have hStartBounds := cylinder_offAxis_bounds hStart.1
  have hEndBounds := cylinder_offAxis_bounds hEnd.1
  have hAtBounds := cylinder_offAxis_bounds hAt.1
  have ha1 : C.a1 < D.endpoint := lt_of_lt_of_le hEndBounds.2.1 hEndBounds.2.2
  have hOut := source_radius_outgoing_strictMonoOn_domain hSource hEndBounds.1 ha1
  have hFinalRadius : C.radius ≤ F.r C.a1 D.endpoint := by
    have hLe := hOut.monotoneOn ⟨hEndBounds.2.1.le, hEndBounds.2.2⟩
      ⟨ha1.le, le_rfl⟩ hEndBounds.2.2
    simpa only [hEnd.2] using hLe
  have hIncoming := source_radius_incoming_strictAntiOn_domain hSource
    hAtBounds.1 hu.2.le ha1.le le_rfl ha1
  have hRadiusStrict : F.r C.a1 D.endpoint < F.r u D.endpoint :=
    hIncoming ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2
  have hLevelStrict := hFinalRadius.trans_lt hRadiusStrict
  refine ⟨lt_of_le_of_lt hStartBounds.1 hu.1, hAtBounds.2.1, ?_⟩
  by_contra hNot
  have hEqual : C.boundary u = D.endpoint :=
    le_antisymm hAtBounds.2.2 (not_lt.mp hNot)
  have hRadiusEqual : F.r u D.endpoint = C.radius := by
    simpa only [hEqual] using hAt.2
  rw [hRadiusEqual] at hLevelStrict
  exact lt_irrefl _ hLevelStrict

private theorem spanSingleton_inverse {a : ℝ} (ha : a ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℝ a).inverse =
      ContinuousLinearMap.toSpanSingleton ℝ a⁻¹ := by
  apply ContinuousLinearMap.inverse_eq
  · ext x
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_assoc, ha]
  · ext x
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_assoc, ha]

private theorem spanSingleton_invertible {a : ℝ} (ha : a ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℝ a).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℝ a⁻¹)
  · ext x
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_assoc, ha]
  · ext x
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_assoc, ha]

/-- The ordinary derivative is asserted only in the parameter interval interior;
closed-endpoint derivatives are a separate internal continuation obligation. -/
theorem radiusCylinder_boundary_hasDerivAt_interior {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) {u : ℝ}
    (hu : u ∈ Set.Ioo C.a0 C.a1) :
    HasDerivAt C.boundary (-F.nu u (C.boundary u) / F.lambda u (C.boundary u)) u := by
  have hCoordinates := radiusCylinder_boundary_point_strictInterior hSource hC hu
  let p : Point := (u, C.boundary u)
  have hStrict := source_radius_hasStrictFDerivAt_interior_domain (p := p) hSource
    hCoordinates.1 hCoordinates.2.1 hCoordinates.2.2
  have hPoint := (hC.2.2 u ⟨hu.1.le, hu.2.le⟩).1
  have hLambda : F.lambda u (C.boundary u) ≠ 0 :=
    ne_of_gt (hSource.2.2.1 p hPoint.1).1
  have hRight : radiusGradient F p ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      ContinuousLinearMap.toSpanSingleton ℝ (F.lambda u (C.boundary u)) := by
    ext x
    simp [radiusGradient, p]
  have hLeft : radiusGradient F p ∘L ContinuousLinearMap.inl ℝ ℝ ℝ =
      ContinuousLinearMap.toSpanSingleton ℝ (F.nu u (C.boundary u)) := by
    ext x
    simp [radiusGradient, p]
  have hInvertible : (radiusGradient F p ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hRight]
    exact spanSingleton_invertible hLambda
  let ψ := hStrict.implicitFunctionOfProdDomain hInvertible
  have hImplicit := hStrict.hasStrictFDerivAt_implicitFunctionOfProdDomain hInvertible
  have hDerivative : HasDerivAt ψ
      (-F.nu u (C.boundary u) / F.lambda u (C.boundary u)) u := by
    have hScalar := hImplicit.hasFDerivAt.hasDerivAt
    simpa only [ψ, p, hRight, hLeft, spanSingleton_inverse hLambda,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul,
      mul_one, div_eq_mul_inv, neg_mul, mul_neg, mul_comm] using hScalar
  have hψTendsto : Tendsto ψ (𝓝 u) (𝓝 (C.boundary u)) :=
    hStrict.tendsto_implicitFunctionOfProdDomain hInvertible
  have hGraph : Tendsto (fun x => (x, ψ x)) (𝓝 u) (𝓝 p) :=
    tendsto_id.prodMk_nhds hψTendsto
  let S : Set Point := {q | D.initial < q.1 ∧ q.1 < q.2 ∧ q.2 < D.endpoint}
  have hOpen : IsOpen S :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  have hGraphS : ∀ᶠ x in 𝓝 u, (x, ψ x) ∈ S :=
    hGraph.eventually (hOpen.mem_nhds hCoordinates)
  have hEquation := hStrict.eventually_apply_implicitFunctionOfProdDomain hInvertible
  have hInterval : ∀ᶠ x in 𝓝 u, x ∈ Set.Ioo C.a0 C.a1 := Ioo_mem_nhds hu.1 hu.2
  have hEqual : ψ =ᶠ[𝓝 u] C.boundary := by
    filter_upwards [hGraphS, hEquation, hInterval] with x hx hEquationX hxI
    have hBoundary := hC.2.2 x ⟨hxI.1.le, hxI.2.le⟩
    have hBounds := cylinder_offAxis_bounds hBoundary.1
    have hMono : StrictMonoOn (F.r x) (Set.Icc x D.endpoint) :=
      source_radius_outgoing_strictMonoOn_domain hSource hx.1.le
      (lt_trans hx.2.1 hx.2.2)
    apply hMono.injOn ⟨hx.2.1.le, hx.2.2.le⟩ ⟨hBounds.2.1.le, hBounds.2.2⟩
    have hBase := (hC.2.2 u ⟨hu.1.le, hu.2.le⟩).2
    exact (hEquationX.trans hBase).trans hBoundary.2.symm
  exact hDerivative.congr_of_eventuallyEq hEqual.symm

end ExtensionPrinciple.Proofs
