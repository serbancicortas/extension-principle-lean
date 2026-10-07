import ExtensionPrinciple.Proofs.JointCalculus
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-! Joint interior differentiability of the Hawking mass from its two
characteristic primitive laws. The source correspondence is TeX (1.14),
lines 379–415. No boundary or endpoint regularity is asserted here. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

/-- The outgoing coordinate derivative prescribed for the mass by (1.14). -/
def massGradientU (F : NullFields) (p : Point) : ℝ :=
  (1 - mu F p.1 p.2) * (F.zeta p.1 p.2) ^ 2 / (2 * F.nu p.1 p.2)

/-- The incoming coordinate derivative prescribed for the mass by (1.14). -/
def massGradientV (F : NullFields) (p : Point) : ℝ :=
  (1 - mu F p.1 p.2) * (F.theta p.1 p.2) ^ 2 / (2 * F.lambda p.1 p.2)

/-- The joint differential of the Hawking mass assembled from its two
characteristic derivatives. -/
def massGradient (F : NullFields) (p : Point) : Point →L[ℝ] ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ (massGradientU F p)).coprod
    (ContinuousLinearMap.toSpanSingleton ℝ (massGradientV F p))

theorem source_massGradientU_continuousOn {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F) :
    ContinuousOn (massGradientU F) (originalTriangle ui).points := by
  let Q := (originalTriangle ui).points
  rcases hSource with ⟨⟨_, hNuC1, _, _, hZetaC1⟩, hCentre, hSigns, _⟩
  have hMu : ContinuousOn (fun p : Point => mu F p.1 p.2) Q := hCentre.2.2.1
  have hZeta : ContinuousOn (fun p : Point => F.zeta p.1 p.2) Q := by
    change ContDiffOn ℝ 1 (fun p : Point => F.zeta p.1 p.2) Q at hZetaC1
    exact hZetaC1.continuousOn
  have hNu : ContinuousOn (fun p : Point => F.nu p.1 p.2) Q := by
    change ContDiffOn ℝ 1 (fun p : Point => F.nu p.1 p.2) Q at hNuC1
    exact hNuC1.continuousOn
  have hNumerator : ContinuousOn
      (fun p : Point => (1 - mu F p.1 p.2) * (F.zeta p.1 p.2) ^ 2) Q := by
    exact (continuousOn_const.sub hMu).mul (hZeta.pow 2)
  have hDenominator : ContinuousOn
      (fun p : Point => 2 * F.nu p.1 p.2) Q :=
    continuousOn_const.mul hNu
  have hQuotient : ContinuousOn
      (fun p : Point =>
        ((1 - mu F p.1 p.2) * (F.zeta p.1 p.2) ^ 2) /
          (2 * F.nu p.1 p.2)) Q := by
    refine hNumerator.div hDenominator ?_
    intro p hp
    have hNuNeg := (hSigns p hp).2.1
    exact ne_of_lt (mul_neg_of_pos_of_neg (by norm_num) hNuNeg)
  change ContinuousOn
    (fun p : Point =>
      ((1 - mu F p.1 p.2) * (F.zeta p.1 p.2) ^ 2) /
        (2 * F.nu p.1 p.2)) Q
  simpa [Q] using hQuotient

theorem source_massGradientV_continuousOn {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F) :
    ContinuousOn (massGradientV F) (originalTriangle ui).points := by
  let Q := (originalTriangle ui).points
  rcases hSource with ⟨⟨hLambdaC1, _, _, hThetaC1, _⟩, hCentre, hSigns, _⟩
  have hMu : ContinuousOn (fun p : Point => mu F p.1 p.2) Q := hCentre.2.2.1
  have hTheta : ContinuousOn (fun p : Point => F.theta p.1 p.2) Q := by
    change ContDiffOn ℝ 1 (fun p : Point => F.theta p.1 p.2) Q at hThetaC1
    exact hThetaC1.continuousOn
  have hLambda : ContinuousOn (fun p : Point => F.lambda p.1 p.2) Q := by
    change ContDiffOn ℝ 1 (fun p : Point => F.lambda p.1 p.2) Q at hLambdaC1
    exact hLambdaC1.continuousOn
  have hNumerator : ContinuousOn
      (fun p : Point => (1 - mu F p.1 p.2) * (F.theta p.1 p.2) ^ 2) Q := by
    exact (continuousOn_const.sub hMu).mul (hTheta.pow 2)
  have hDenominator : ContinuousOn
      (fun p : Point => 2 * F.lambda p.1 p.2) Q :=
    continuousOn_const.mul hLambda
  have hQuotient : ContinuousOn
      (fun p : Point =>
        ((1 - mu F p.1 p.2) * (F.theta p.1 p.2) ^ 2) /
          (2 * F.lambda p.1 p.2)) Q := by
    refine hNumerator.div hDenominator ?_
    intro p hp
    have hLambdaPos := (hSigns p hp).1
    exact ne_of_gt (mul_pos (by norm_num) hLambdaPos)
  change ContinuousOn
    (fun p : Point =>
      ((1 - mu F p.1 p.2) * (F.theta p.1 p.2) ^ 2) /
        (2 * F.lambda p.1 p.2)) Q
  simpa [Q] using hQuotient

theorem source_massGradient_continuousOn {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F) :
    ContinuousOn (massGradient F) (originalTriangle ui).points := by
  let Q := (originalTriangle ui).points
  have hU : ContinuousOn (massGradientU F) Q := source_massGradientU_continuousOn hSource
  have hV : ContinuousOn (massGradientV F) Q := source_massGradientV_continuousOn hSource
  have hUCLM : ContinuousOn
      (fun p : Point => ContinuousLinearMap.toSpanSingleton ℝ (massGradientU F p)) Q :=
    Continuous.comp_continuousOn'
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous hU
  have hVCLM : ContinuousOn
      (fun p : Point => ContinuousLinearMap.toSpanSingleton ℝ (massGradientV F p)) Q :=
    Continuous.comp_continuousOn'
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous hV
  have hPair : ContinuousOn
      (fun p : Point =>
        (ContinuousLinearMap.toSpanSingleton ℝ (massGradientU F p),
          ContinuousLinearMap.toSpanSingleton ℝ (massGradientV F p))) Q :=
    hUCLM.prodMk hVCLM
  have hCoprod : ContinuousOn (massGradient F) Q := by
    change ContinuousOn
      (fun p : Point =>
        (ContinuousLinearMap.toSpanSingleton ℝ (massGradientU F p)).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (massGradientV F p))) Q
    exact Continuous.comp_continuousOn'
      (ContinuousLinearMap.coprodEquivL (S := ℝ)).continuous hPair
  simpa [Q] using hCoprod

theorem source_mass_hasStrictFDerivAt_interior {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F) {p : Point}
    (hp : p ∈ strictTriangleInterior ui) :
    HasStrictFDerivAt (fun q : Point => F.m q.1 q.2)
      (massGradient F p) p := by
  have hSourceForContinuity := hSource
  rcases hSource with ⟨_, _, _, hEquations⟩
  rcases hEquations with ⟨_, _, _, _, _, _, hMassUlaw, hMassVlaw, _, _⟩
  let f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun u v =>
    ContinuousLinearMap.toSpanSingleton ℝ (massGradientU F (u, v))
  let f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun u v =>
    ContinuousLinearMap.toSpanSingleton ℝ (massGradientV F (u, v))
  have hOpen := strictTriangleInterior_isOpen ui
  have hInterior : ∀ᶠ q in 𝓝 p, q ∈ strictTriangleInterior ui :=
    hOpen.mem_nhds hp
  have hQNhds : (originalTriangle ui).points ∈ 𝓝 p :=
    Filter.mem_of_superset (hOpen.mem_nhds hp)
      strictTriangleInterior_subset_originalTriangle
  have hMassU : ∀ᶠ q in 𝓝 p,
      HasFDerivAt (fun u => F.m u q.2) (↿f₁ q) q.1 := by
    filter_upwards [hInterior] with q hq
    have hqQ := strictTriangleInterior_subset_originalTriangle hq
    have hqOff : q ∈ (originalTriangle ui).offAxis := by
      rcases hq with ⟨_, huv, _⟩
      exact ⟨hqQ, huv⟩
    have hWithin := hMassUlaw q hqOff
    have hAt := hWithin.hasDerivAt (strictTriangleInterior_uSlice_mem_nhds hq)
    change HasFDerivAt (fun u => F.m u q.2)
      (ContinuousLinearMap.toSpanSingleton ℝ (massGradientU F q)) q.1
    exact hAt.hasFDerivAt
  have hMassV : ∀ᶠ q in 𝓝 p,
      HasFDerivAt (fun v => F.m q.1 v) (↿f₂ q) q.2 := by
    filter_upwards [hInterior] with q hq
    have hqQ := strictTriangleInterior_subset_originalTriangle hq
    have hqOff : q ∈ (originalTriangle ui).offAxis := by
      rcases hq with ⟨_, huv, _⟩
      exact ⟨hqQ, huv⟩
    have hWithin := hMassVlaw q hqOff
    have hAt := hWithin.hasDerivAt (strictTriangleInterior_vSlice_mem_nhds hq)
    change HasFDerivAt (fun v => F.m q.1 v)
      (ContinuousLinearMap.toSpanSingleton ℝ (massGradientV F q)) q.2
    exact hAt.hasFDerivAt
  have hF₁Cont : ContinuousAt ↿f₁ p := by
    have hU := source_massGradientU_continuousOn hSourceForContinuity
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
      (hU.continuousAt hQNhds)
  have hF₂Cont : ContinuousAt ↿f₂ p := by
    have hV := source_massGradientV_continuousOn hSourceForContinuity
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
      (hV.continuousAt hQNhds)
  have hStrict := hasStrictFDerivAt_uncurry_coprod
    (f := F.m) (f₁ := f₁) (f₂ := f₂) hMassU hMassV hF₁Cont hF₂Cont
  change HasStrictFDerivAt ↿F.m
    ((↿f₁ p).coprod (↿f₂ p)) p
  exact hStrict

end ExtensionPrinciple.Proofs
