import ExtensionPrinciple.Proofs.JointMassCalculus
import ExtensionPrinciple.Proofs.JointBoundaryCalculus
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Boundary-aware joint differentiability of the Hawking mass on the original
punctured triangle. The clipped extension uses only the regularity and
primitive mass laws from TeX lines 58–117 and 379–415. It adds no endpoint
claim at (0,0). -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology
open scoped ContDiff

theorem source_mass_hasFDerivWithinAt_clippedTriangle
    {ui b : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui < b) (hb0 : b < 0) {p : Point}
    (hp : p ∈ clippedTriangle ui b) :
    HasFDerivWithinAt (fun q : Point => F.m q.1 q.2)
      (massGradient F p) (clippedTriangle ui b) p := by
  let S := strictClippedTriangle ui b
  let K := clippedTriangle ui b
  let Q := (originalTriangle ui).points
  have hClosure : closure S = K := by
    exact strictClippedTriangle_closure_eq_clippedTriangle hui hb0
  have hSsubK : S ⊆ K := by
    intro q hq
    rcases hq with ⟨⟨hqu, hqv, hq0⟩, hqb⟩
    exact ⟨hqu.le, hqv.le, hq0.le, hqb.le⟩
  have hKsubQ : K ⊆ Q := clippedTriangle_subset_originalTriangle hb0
  have hSsubQ : S ⊆ Q := hSsubK.trans hKsubQ
  have hDiff : DifferentiableOn ℝ (fun q : Point => F.m q.1 q.2) S := by
    intro q hq
    exact (source_mass_hasStrictFDerivAt_interior hSource
      (strictClippedTriangle_subset_strictTriangleInterior ui b hq)).differentiableAt.differentiableWithinAt
  have hConv : Convex ℝ S := strictClippedTriangle_isConvex ui b
  have hOpen : IsOpen S := strictClippedTriangle_isOpen ui b
  have hContinuous : ∀ y ∈ closure S,
      ContinuousWithinAt (fun q : Point => F.m q.1 q.2) S y := by
    intro y hy
    have hyK : y ∈ K := by rw [← hClosure]; exact hy
    have hyQ : y ∈ Q := hKsubQ hyK
    have hMcont : ContinuousWithinAt (fun q : Point => F.m q.1 q.2) Q y :=
      hSource.2.1.2.1 y hyQ
    exact hMcont.mono hSsubQ
  have hpQ : p ∈ Q := hKsubQ hp
  have hGradContinuous : ContinuousWithinAt (massGradient F) Q p :=
    source_massGradient_continuousOn hSource p hpQ
  have hGradTendsto : Tendsto (massGradient F) (𝓝[S] p)
      (𝓝 (massGradient F p)) := by
    exact tendsto_nhdsWithin_mono_left hSsubQ hGradContinuous
  have hFDerivEventually :
      (fun q => fderiv ℝ (fun z : Point => F.m z.1 z.2) q) =ᶠ[𝓝[S] p]
        (fun q => massGradient F q) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hStrict := source_mass_hasStrictFDerivAt_interior hSource
      (strictClippedTriangle_subset_strictTriangleInterior ui b hq)
    exact hStrict.hasFDerivAt.fderiv
  have hFDerivTendsto : Tendsto
      (fun q => fderiv ℝ (fun z : Point => F.m z.1 z.2) q) (𝓝[S] p)
      (𝓝 (massGradient F p)) := by
    rw [tendsto_congr' hFDerivEventually]
    exact hGradTendsto
  have hWithinClosure := hasFDerivWithinAt_closure_of_tendsto_fderiv
    hDiff hConv hOpen hContinuous hFDerivTendsto
  rw [hClosure] at hWithinClosure
  exact hWithinClosure

theorem source_mass_hasFDerivWithinAt_originalTriangle
    {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F) {p : Point}
    (hp : p ∈ (originalTriangle ui).points) :
    HasFDerivWithinAt (fun q : Point => F.m q.1 q.2)
      (massGradient F p) (originalTriangle ui).points p := by
  rcases (originalTriangle_mem_iff ui p).mp hp with ⟨hui, _, hu0, _⟩
  let b : ℝ := p.1 / 2
  have hpLtB : p.1 < b := by
    dsimp [b]
    linarith
  have huiB : ui < b := lt_of_le_of_lt hui hpLtB
  have hb0 : b < 0 := by
    dsimp [b]
    linarith
  have hpK : p ∈ clippedTriangle ui b := by
    rw [clippedTriangle_eq_originalTriangle_inter hb0]
    exact ⟨hp, hpLtB.le⟩
  have hUopen : IsOpen {q : Point | q.1 < b} :=
    isOpen_lt continuous_fst continuous_const
  have hU : {q : Point | q.1 < b} ∈ 𝓝 p := hUopen.mem_nhds hpLtB
  have hInter : (originalTriangle ui).points ∩ {q : Point | q.1 < b} ∈
      𝓝[(originalTriangle ui).points] p :=
    inter_mem_nhdsWithin _ hU
  have hKnhds : clippedTriangle ui b ∈ 𝓝[(originalTriangle ui).points] p :=
    Filter.mem_of_superset hInter (by
      intro q hq
      rw [clippedTriangle_eq_originalTriangle_inter hb0]
      rcases hq with ⟨hqQ, hqU⟩
      change q.1 < b at hqU
      exact ⟨hqQ, hqU.le⟩)
  have hK := source_mass_hasFDerivWithinAt_clippedTriangle
    hSource huiB hb0 hpK
  exact hK.mono_of_mem_nhdsWithin hKnhds

theorem source_mass_C1On_originalTriangle {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F) :
    C1On (originalTriangle ui) F.m := by
  change ContDiffOn ℝ 1
    (fun p : Point => F.m p.1 p.2) (originalTriangle ui).points
  by_cases hui0 : ui < 0
  · have hUnique := originalTriangle_points_uniqueDiffOn hui0
    have hidx : (0 : ℕ∞ω) + 1 = 1 := by norm_num
    rw [← hidx]
    rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) hUnique]
    refine ⟨?_, ⟨fun p : Point => massGradient F p, ?_, ?_⟩⟩
    · intro h
      norm_num at h
    · exact contDiffOn_zero.mpr (source_massGradient_continuousOn hSource)
    · intro p hp
      exact source_mass_hasFDerivWithinAt_originalTriangle hSource hp
  · have hEmpty : (originalTriangle ui).points = ∅ := by
      ext p
      constructor
      · intro hp
        rcases (originalTriangle_mem_iff ui p).mp hp with ⟨hui, _, hu0, _⟩
        linarith
      · intro hp
        simp at hp
    rw [hEmpty]
    exact contDiffOn_empty

end ExtensionPrinciple.Proofs
