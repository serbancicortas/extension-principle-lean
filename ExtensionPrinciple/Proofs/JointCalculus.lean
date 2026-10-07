import ExtensionPrinciple.Proofs.RadialCalculus
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-! Joint interior differentiability of the radius from its two characteristic laws.
The source correspondence is TeX (1.1c), (1.8), and (1.14), lines 58–117 and
379–415. This file proves only the strict-interior statement; it makes no
boundary extension claim. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

def strictTriangleInterior (ui : ℝ) : Set Point :=
  {p | ui < p.1 ∧ p.1 < p.2 ∧ p.2 < 0}

def radiusGradient (F : NullFields) (p : Point) : Point →L[ℝ] ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ (F.nu p.1 p.2)).coprod
    (ContinuousLinearMap.toSpanSingleton ℝ (F.lambda p.1 p.2))

theorem strictTriangleInterior_isOpen (ui : ℝ) :
    IsOpen (strictTriangleInterior ui) := by
  change IsOpen
    ({p : Point | ui < p.1} ∩
      ({p : Point | p.1 < p.2} ∩ {p : Point | p.2 < 0}))
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))

theorem strictTriangleInterior_subset_originalTriangle {ui : ℝ} :
    strictTriangleInterior ui ⊆ (originalTriangle ui).points := by
  intro p hp
  rcases hp with ⟨hui, huv, hv0⟩
  exact (originalTriangle_mem_iff ui p).mpr
    ⟨hui.le, huv.le, lt_trans huv hv0, hv0.le⟩

theorem strictTriangleInterior_uSlice_mem_nhds {ui : ℝ} {p : Point}
    (hp : p ∈ strictTriangleInterior ui) :
    (originalTriangle ui).uSlice p.2 ∈ 𝓝 p.1 := by
  rcases hp with ⟨hui, huv, hv0⟩
  have hSlice : (originalTriangle ui).uSlice p.2 = Set.Icc ui p.2 := by
    ext u
    rw [originalTriangle_uSlice_mem_iff ui p.2 u hv0.le]
    constructor
    · rintro ⟨hui', huv', _⟩
      exact ⟨hui', huv'⟩
    · rintro ⟨hui', huv'⟩
      exact ⟨hui', huv', lt_of_le_of_lt huv' hv0⟩
  rw [hSlice]
  exact Filter.mem_of_superset (Ioo_mem_nhds hui huv) fun x hx =>
    ⟨hx.1.le, hx.2.le⟩

theorem strictTriangleInterior_vSlice_mem_nhds {ui : ℝ} {p : Point}
    (hp : p ∈ strictTriangleInterior ui) :
    (originalTriangle ui).vSlice p.1 ∈ 𝓝 p.2 := by
  rcases hp with ⟨hui, huv, hv0⟩
  rw [originalTriangle_vSlice_eq_Icc ui p.1 hui.le (lt_trans huv hv0)]
  exact Filter.mem_of_superset (Ioo_mem_nhds huv hv0) fun x hx =>
    ⟨hx.1.le, hx.2.le⟩

theorem source_radius_hasStrictFDerivAt_interior {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F) {p : Point}
    (hp : p ∈ strictTriangleInterior ui) :
    HasStrictFDerivAt (fun q : Point => F.r q.1 q.2)
      (radiusGradient F p) p := by
  let f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun u v =>
    ContinuousLinearMap.toSpanSingleton ℝ (F.nu u v)
  let f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun u v =>
    ContinuousLinearMap.toSpanSingleton ℝ (F.lambda u v)
  have hOpen := strictTriangleInterior_isOpen ui
  have hInterior : ∀ᶠ q in 𝓝 p, q ∈ strictTriangleInterior ui :=
    hOpen.mem_nhds hp
  have hQNhds : (originalTriangle ui).points ∈ 𝓝 p :=
    Filter.mem_of_superset (hOpen.mem_nhds hp)
      strictTriangleInterior_subset_originalTriangle
  have hRadiusU : ∀ᶠ q in 𝓝 p,
      HasFDerivAt (fun u => F.r u q.2) (↿f₁ q) q.1 := by
    filter_upwards [hInterior] with q hq
    have hqQ : q ∈ (originalTriangle ui).points :=
      strictTriangleInterior_subset_originalTriangle hq
    have hWithin := hSource.2.2.2.1 q hqQ
    have hAt := hWithin.hasDerivAt
      (strictTriangleInterior_uSlice_mem_nhds hq)
    change HasFDerivAt (fun u => F.r u q.2)
      (ContinuousLinearMap.toSpanSingleton ℝ (F.nu q.1 q.2)) q.1
    exact hAt.hasFDerivAt
  have hRadiusV : ∀ᶠ q in 𝓝 p,
      HasFDerivAt (fun v => F.r q.1 v) (↿f₂ q) q.2 := by
    filter_upwards [hInterior] with q hq
    have hqQ : q ∈ (originalTriangle ui).points :=
      strictTriangleInterior_subset_originalTriangle hq
    have hWithin := hSource.2.2.2.2.1 q hqQ
    have hAt := hWithin.hasDerivAt
      (strictTriangleInterior_vSlice_mem_nhds hq)
    change HasFDerivAt (fun v => F.r q.1 v)
      (ContinuousLinearMap.toSpanSingleton ℝ (F.lambda q.1 q.2)) q.2
    exact hAt.hasFDerivAt
  have hNuCont : ContinuousAt (fun q : Point => F.nu q.1 q.2) p := by
    exact hSource.1.2.1.continuousOn.continuousAt hQNhds
  have hLambdaCont : ContinuousAt (fun q : Point => F.lambda q.1 q.2) p := by
    exact hSource.1.1.continuousOn.continuousAt hQNhds
  have hF₁Cont : ContinuousAt ↿f₁ p := by
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
      hNuCont
  have hF₂Cont : ContinuousAt ↿f₂ p := by
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
      hLambdaCont
  have hStrict := hasStrictFDerivAt_uncurry_coprod
    (f := F.r) (f₁ := f₁) (f₂ := f₂) hRadiusU hRadiusV hF₁Cont hF₂Cont
  change HasStrictFDerivAt ↿F.r
    ((↿f₁ p).coprod (↿f₂ p)) p
  exact hStrict

theorem source_radius_differentiableOn_strictTriangleInterior
    {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F) :
    DifferentiableOn ℝ (fun p : Point => F.r p.1 p.2)
      (strictTriangleInterior ui) := by
  intro p hp
  exact (source_radius_hasStrictFDerivAt_interior hSource hp).differentiableAt.differentiableWithinAt

end ExtensionPrinciple.Proofs
