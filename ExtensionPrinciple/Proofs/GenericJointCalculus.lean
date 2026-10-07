import ExtensionPrinciple.Proofs.JointCalculus

/-! Joint radius calculus in the strict interior of either triangular domain.
Source: latest TeX 58–117,379–415,487–492. This bridge uses the primitive
partial laws and continuous first-order fields; it assumes no joint radius
regularity and makes no boundary claim. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem source_radius_hasStrictFDerivAt_interior_domain
    {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {p : Point}
    (hInitial : D.initial < p.1) (hAxis : p.1 < p.2)
    (hFuture : p.2 < D.endpoint) :
    HasStrictFDerivAt (fun q : Point => F.r q.1 q.2) (radiusGradient F p) p := by
  let S : Set Point := {q | D.initial < q.1 ∧ q.1 < q.2 ∧ q.2 < D.endpoint}
  have hp : p ∈ S := ⟨hInitial, hAxis, hFuture⟩
  have hOpen : IsOpen S :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  have hSub : S ⊆ D.points := by
    intro q hq
    rcases D with ⟨a, b, future⟩
    cases future
    · exact ⟨hq.1.le, hq.2.1.le, lt_trans hq.2.1 hq.2.2, hq.2.2.le⟩
    · exact ⟨hq.1.le, hq.2.1.le, (lt_trans hq.2.1 hq.2.2).le, hq.2.2.le⟩
  have hUSlice : ∀ q ∈ S, D.uSlice q.2 ∈ 𝓝 q.1 := by
    intro q hq
    apply Filter.mem_of_superset (Ioo_mem_nhds hq.1 hq.2.1)
    intro u hu
    exact hSub ⟨hu.1, hu.2, hq.2.2⟩
  have hVSlice : ∀ q ∈ S, D.vSlice q.1 ∈ 𝓝 q.2 := by
    intro q hq
    apply Filter.mem_of_superset (Ioo_mem_nhds hq.2.1 hq.2.2)
    intro v hv
    exact hSub ⟨hq.1, hv.1, hv.2⟩
  let f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun u v =>
    ContinuousLinearMap.toSpanSingleton ℝ (F.nu u v)
  let f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun u v =>
    ContinuousLinearMap.toSpanSingleton ℝ (F.lambda u v)
  have hInterior : ∀ᶠ q in 𝓝 p, q ∈ S := hOpen.mem_nhds hp
  have hDnhds : D.points ∈ 𝓝 p := Filter.mem_of_superset hInterior hSub
  have hRadiusU : ∀ᶠ q in 𝓝 p,
      HasFDerivAt (fun u => F.r u q.2) (↿f₁ q) q.1 := by
    filter_upwards [hInterior] with q hq
    have hWithin := hSource.2.2.2.1 q (hSub hq)
    have hAt := hWithin.hasDerivAt (hUSlice q hq)
    change HasFDerivAt (fun u => F.r u q.2)
      (ContinuousLinearMap.toSpanSingleton ℝ (F.nu q.1 q.2)) q.1
    exact hAt.hasFDerivAt
  have hRadiusV : ∀ᶠ q in 𝓝 p,
      HasFDerivAt (fun v => F.r q.1 v) (↿f₂ q) q.2 := by
    filter_upwards [hInterior] with q hq
    have hWithin := hSource.2.2.2.2.1 q (hSub hq)
    have hAt := hWithin.hasDerivAt (hVSlice q hq)
    change HasFDerivAt (fun v => F.r q.1 v)
      (ContinuousLinearMap.toSpanSingleton ℝ (F.lambda q.1 q.2)) q.2
    exact hAt.hasFDerivAt
  have hNuCont : ContinuousAt (fun q : Point => F.nu q.1 q.2) p :=
    hSource.1.2.1.continuousOn.continuousAt hDnhds
  have hLambdaCont : ContinuousAt (fun q : Point => F.lambda q.1 q.2) p :=
    hSource.1.1.continuousOn.continuousAt hDnhds
  have hF₁Cont : ContinuousAt ↿f₁ p :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp hNuCont
  have hF₂Cont : ContinuousAt ↿f₂ p :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp hLambdaCont
  have hStrict := hasStrictFDerivAt_uncurry_coprod
    (f := F.r) (f₁ := f₁) (f₂ := f₂) hRadiusU hRadiusV hF₁Cont hF₂Cont
  change HasStrictFDerivAt ↿F.r ((↿f₁ p).coprod (↿f₂ p)) p
  exact hStrict

end ExtensionPrinciple.Proofs
