import ExtensionPrinciple.Proofs.SmallExteriorChartDerivative
import ExtensionPrinciple.Proofs.DerivativeTotalVariation
import ExtensionPrinciple.Proofs.BoundaryVariationChart
import ExtensionPrinciple.Proofs.BoundaryTimeDuration

/-! Small exterior total variation on a short actual boundary-time interval.
Source: latest TeX 1787–1793. The derivative estimate is transported to the
single boundary-time chart, then the chart variation is transported back to
the original endpoint labels. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Set
open scoped ENNReal

/-- A positive duration budget turns the small chart derivative into a finite
bound for the actual alpha-ratio variation on every qualifying subinterval.
The constant is chosen before the cylinder, exterior threshold, and endpoints. -/
theorem source_smallExterior_boundary_variation_bound
    {ui ℓ Λ κ H : ℝ} {F : NullFields}
    (hData : Internal.OriginalData ui F)
    (hBV410 : AlphaRatioULaw (originalTriangle ui) F)
    (hBV52 : WeightedAlphaDerivativeULaw (originalTriangle ui) F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hScalar : Internal.ScalarConclusion ui F)
    (hInterpolation : Internal.RadialInterpolationConclusion ui F)
    (hH : 0 < H) :
    ∃ C_H : ℝ, 0 < C_H ∧
      ∀ (C : Internal.RadiusCylinder) (ε a b : ℝ),
        0 < ε →
        Internal.IsRadiusCylinder (originalTriangle ui) F C →
        (∀ t v, (t,v) ∈ (originalTriangle ui).points →
          t ∈ Icc C.a0 C.a1 → C.radius ≤ F.r t v → mu F t v ≤ ε) →
        a ∈ Icc C.a0 C.a1 → b ∈ Icc C.a0 C.a1 → a ≤ b →
        C.radius / (ℓ*ε) ≤ a-C.a0 →
        Internal.boundaryDuration F C a b ≤ H*C.radius →
        Internal.boundaryVariation F C a b ≤ ENNReal.ofReal (C_H*ε) ∧
        Internal.boundaryVariation F C a b ≠ ⊤ ∧
        ∃ V : ℝ, Internal.IsVariationValue F C a b V ∧ V ≤ C_H*ε := by
  obtain ⟨D,hDpos,hChartSlope⟩ :=
    source_smallExterior_boundary_chartAlphaRatio_derivative_bound
      hData hBV410 hBV52 hGeometry hScalar hInterpolation
  let C_H := D*H
  have hC_Hpos : 0 < C_H := mul_pos hDpos hH
  refine ⟨C_H,hC_Hpos,?_⟩
  intro C ε a b hε hC hExterior ha hb hab hWait hDuration
  let hSource := hData.2.1
  let τ := radiusCylinderBoundaryTime F C
  let inv := radiusCylinderOutgoingTimeInverse F C
  let f : ℝ → ℝ := fun s => alphaRatio F (inv s) (C.boundary (inv s))
  let f' : ℝ → ℝ := fun s =>
    (weightedAlphaDerivative (originalTriangle ui) F (inv s) (C.boundary (inv s)) +
      mu F (inv s) (C.boundary (inv s)) /
        (1-mu F (inv s) (C.boundary (inv s))) *
        scalarRatio F (inv s) (C.boundary (inv s))) / C.radius
  let M := D*ε/C.radius
  have hTime := radiusCylinder_boundaryTime_calculus hSource hC
  have hNormalization := radiusCylinder_chart_boundary_normalization hSource hC
  have hInverse := radiusCylinder_coordinate_inverse_properties hSource hC
  have hStart : C.a0 ∈ Icc C.a0 C.a1 := ⟨le_rfl,hC.1.le⟩
  have hEnd : C.a1 ∈ Icc C.a0 C.a1 := ⟨hC.1.le,le_rfl⟩
  have hTauStart : 0 ≤ τ a := by
    rw [← hNormalization.1]
    exact hTime.2.2.monotoneOn hStart ha ha.1
  have hTauEnd : τ b ≤ τ C.a1 := hTime.2.2.monotoneOn hb hEnd hb.2
  have hTauSub : Icc (τ a) (τ b) ⊆ Icc 0 (τ C.a1) := by
    intro s hs
    exact ⟨hTauStart.trans hs.1,hs.2.trans hTauEnd⟩
  have hTauAB : τ a ≤ τ b := hTime.2.2.monotoneOn ha hb hab
  have hDurationEq := radiusCylinder_boundaryDuration_eq_time_difference
    hSource hC ha hb hab
  have hDeltaBound : τ b-τ a ≤ H*C.radius := by
    rw [← hDurationEq]
    exact hDuration
  have hMnonneg : 0 ≤ M := by
    dsimp [M]
    exact div_nonneg (mul_nonneg hDpos.le hε.le) hC.2.1.le
  have hMDelta : M*(τ b-τ a) ≤ C_H*ε := by
    calc
      M*(τ b-τ a) ≤ M*(H*C.radius) :=
        mul_le_mul_of_nonneg_left hDeltaBound hMnonneg
      _ = C_H*ε := by
        dsimp [M,C_H]
        field_simp [ne_of_gt hC.2.1]
  have hDerivative : ∀ s ∈ Icc (τ a) (τ b), HasDerivWithinAt f (f' s)
      (Icc (τ a) (τ b)) s := by
    intro s hs
    have hsFull : s ∈ Icc 0 (τ C.a1) := hTauSub hs
    have huMem : inv s ∈ Icc C.a0 C.a1 := hInverse.2.1.2.1 s hsFull
    have hTauInv : τ (inv s) = s := hInverse.2.1.2.2.2 s hsFull
    have haLeU : a ≤ inv s := by
      by_contra hNot
      have hInvLt : inv s < a := lt_of_not_ge hNot
      have hStrict := hTime.2.2 huMem ha hInvLt
      change τ (inv s) < τ a at hStrict
      rw [hTauInv] at hStrict
      exact (not_lt_of_ge hs.1) hStrict
    have hWaitS : C.radius/(ℓ*ε) ≤ inv s-C.a0 := by
      linarith only [hWait,haLeU]
    obtain ⟨hDeriv,_⟩ :=
      hChartSlope C ε hε hC hExterior s hsFull hWaitS
    simpa only [f,f',inv] using hDeriv.mono hTauSub
  have hDerivativeBound : ∀ s ∈ Icc (τ a) (τ b), |f' s| ≤ M := by
    intro s hs
    have hsFull : s ∈ Icc 0 (τ C.a1) := hTauSub hs
    have huMem : inv s ∈ Icc C.a0 C.a1 := hInverse.2.1.2.1 s hsFull
    have hTauInv : τ (inv s) = s := hInverse.2.1.2.2.2 s hsFull
    have haLeU : a ≤ inv s := by
      by_contra hNot
      have hInvLt : inv s < a := lt_of_not_ge hNot
      have hStrict := hTime.2.2 huMem ha hInvLt
      change τ (inv s) < τ a at hStrict
      rw [hTauInv] at hStrict
      exact (not_lt_of_ge hs.1) hStrict
    have hWaitS : C.radius/(ℓ*ε) ≤ inv s-C.a0 := by
      linarith only [hWait,haLeU]
    obtain ⟨_,hSlope⟩ :=
      hChartSlope C ε hε hC hExterior s hsFull hWaitS
    simpa only [f',inv,M] using hSlope
  have hTV := interval_derivative_total_variation_bound hTauAB hMnonneg
    hDerivative hDerivativeBound
  have hChartEq := radiusCylinder_boundaryVariation_chart_restriction
    hSource hC hC le_rfl le_rfl ha hb hab
  have hChartEq' : eVariationOn f (Icc (τ a) (τ b)) =
      Internal.boundaryVariation F C a b := by
    simpa only [f,inv,τ,Internal.boundaryTrace] using hChartEq
  have hVariationBound : Internal.boundaryVariation F C a b ≤
      ENNReal.ofReal (C_H*ε) := by
    rw [← hChartEq']
    exact hTV.1.trans (ENNReal.ofReal_le_ofReal hMDelta)
  have hVariationFinite : Internal.boundaryVariation F C a b ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hVariationBound
  have hRealBound :
      (Internal.boundaryVariation F C a b).toReal ≤ C_H*ε := by
    rw [← hChartEq']
    exact hTV.2.2.trans hMDelta
  refine ⟨hVariationBound,hVariationFinite,?_⟩
  refine ⟨(Internal.boundaryVariation F C a b).toReal,?_,hRealBound⟩
  exact ⟨ENNReal.toReal_nonneg,(ENNReal.ofReal_toReal hVariationFinite).symm⟩

end ExtensionPrinciple.Proofs
