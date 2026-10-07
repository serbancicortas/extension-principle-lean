import ExtensionPrinciple.Proofs.ClippedDomains
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Joint differentiability of the radius on actual compact clipped domains.
This uses only the local source equations and C¹ coefficients from TeX
lines 58–117 and 332–415. No assertion concerns the missing endpoint (0,0). -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology
open scoped ContDiff

theorem source_radiusGradient_continuousOn {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F) :
    ContinuousOn (radiusGradient F) (originalTriangle ui).points := by
  let Q := (originalTriangle ui).points
  have hNu : ContinuousOn (fun p : Point => F.nu p.1 p.2) Q :=
    hSource.1.2.1.continuousOn
  have hLambda : ContinuousOn (fun p : Point => F.lambda p.1 p.2) Q :=
    hSource.1.1.continuousOn
  have hNuCLM : ContinuousOn
      (fun p : Point => ContinuousLinearMap.toSpanSingleton ℝ (F.nu p.1 p.2)) Q :=
    Continuous.comp_continuousOn'
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous hNu
  have hLambdaCLM : ContinuousOn
      (fun p : Point => ContinuousLinearMap.toSpanSingleton ℝ (F.lambda p.1 p.2)) Q :=
    Continuous.comp_continuousOn'
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous hLambda
  have hPair : ContinuousOn
      (fun p : Point =>
        (ContinuousLinearMap.toSpanSingleton ℝ (F.nu p.1 p.2),
          ContinuousLinearMap.toSpanSingleton ℝ (F.lambda p.1 p.2))) Q :=
    hNuCLM.prodMk hLambdaCLM
  have hCoprod : ContinuousOn (radiusGradient F) Q := by
    change ContinuousOn
      (fun p : Point =>
        (ContinuousLinearMap.toSpanSingleton ℝ (F.nu p.1 p.2)).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (F.lambda p.1 p.2))) Q
    exact Continuous.comp_continuousOn'
      (ContinuousLinearMap.coprodEquivL (S := ℝ)).continuous hPair
  simpa [Q] using hCoprod

theorem source_radius_hasFDerivWithinAt_clippedTriangle
    {ui b : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui < b) (hb0 : b < 0) {p : Point}
    (hp : p ∈ clippedTriangle ui b) :
    HasFDerivWithinAt (fun q : Point => F.r q.1 q.2)
      (radiusGradient F p) (clippedTriangle ui b) p := by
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
  have hDiff : DifferentiableOn ℝ (fun q : Point => F.r q.1 q.2) S := by
    exact (source_radius_differentiableOn_strictTriangleInterior hSource).mono
      (strictClippedTriangle_subset_strictTriangleInterior ui b)
  have hConv : Convex ℝ S := strictClippedTriangle_isConvex ui b
  have hOpen : IsOpen S := strictClippedTriangle_isOpen ui b
  have hContinuous : ∀ y ∈ closure S,
      ContinuousWithinAt (fun q : Point => F.r q.1 q.2) S y := by
    intro y hy
    have hyK : y ∈ K := by rw [← hClosure]; exact hy
    have hyQ : y ∈ Q := hKsubQ hyK
    have hRcont : ContinuousWithinAt (fun q : Point => F.r q.1 q.2) Q y :=
      hSource.2.1.1 y hyQ
    exact hRcont.mono hSsubQ
  have hpQ : p ∈ Q := hKsubQ hp
  have hGradContinuous : ContinuousWithinAt (radiusGradient F) Q p :=
    source_radiusGradient_continuousOn hSource p hpQ
  have hGradTendsto : Tendsto (radiusGradient F) (𝓝[S] p)
      (𝓝 (radiusGradient F p)) := by
    exact tendsto_nhdsWithin_mono_left hSsubQ hGradContinuous
  have hFDerivEventually : (fun q => fderiv ℝ (fun z : Point => F.r z.1 z.2) q) =ᶠ[𝓝[S] p]
      (fun q => radiusGradient F q) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hStrict := source_radius_hasStrictFDerivAt_interior hSource
      (strictClippedTriangle_subset_strictTriangleInterior ui b hq)
    exact hStrict.hasFDerivAt.fderiv
  have hFDerivTendsto : Tendsto
      (fun q => fderiv ℝ (fun z : Point => F.r z.1 z.2) q) (𝓝[S] p)
      (𝓝 (radiusGradient F p)) := by
    rw [tendsto_congr' hFDerivEventually]
    exact hGradTendsto
  have hWithinClosure := hasFDerivWithinAt_closure_of_tendsto_fderiv
    hDiff hConv hOpen hContinuous hFDerivTendsto
  rw [hClosure] at hWithinClosure
  exact hWithinClosure

theorem clippedTriangle_eq_originalTriangle_inter {ui b : ℝ} (hb0 : b < 0) :
    clippedTriangle ui b =
      (originalTriangle ui).points ∩ {p : Point | p.1 ≤ b} := by
  ext p
  change (ui ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 0 ∧ p.1 ≤ b) ↔
    ((ui ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 < 0 ∧ p.2 ≤ 0) ∧ p.1 ≤ b)
  constructor
  · rintro ⟨hui, huv, hv0, hub⟩
    exact ⟨⟨hui, huv, lt_of_le_of_lt hub hb0, hv0⟩, hub⟩
  · rintro ⟨⟨hui, huv, _, hv0⟩, hub⟩
    exact ⟨hui, huv, hv0, hub⟩

theorem source_radius_hasFDerivWithinAt_originalTriangle
    {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F) {p : Point}
    (hp : p ∈ (originalTriangle ui).points) :
    HasFDerivWithinAt (fun q : Point => F.r q.1 q.2)
      (radiusGradient F p) (originalTriangle ui).points p := by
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
  have hK := source_radius_hasFDerivWithinAt_clippedTriangle
    hSource huiB hb0 hpK
  exact hK.mono_of_mem_nhdsWithin hKnhds

theorem source_radius_C1On_originalTriangle {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F) :
    C1On (originalTriangle ui) F.r := by
  change ContDiffOn ℝ 1
    (fun p : Point => F.r p.1 p.2) (originalTriangle ui).points
  by_cases hui0 : ui < 0
  · have hUnique := originalTriangle_points_uniqueDiffOn hui0
    have hidx : (0 : ℕ∞ω) + 1 = 1 := by norm_num
    rw [← hidx]
    rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) hUnique]
    refine ⟨?_, ⟨fun p : Point => radiusGradient F p, ?_, ?_⟩⟩
    · intro h
      norm_num at h
    · exact contDiffOn_zero.mpr (source_radiusGradient_continuousOn hSource)
    · intro p hp
      exact source_radius_hasFDerivWithinAt_originalTriangle hSource hp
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
