import ExtensionPrinciple.Proofs.SmallMassWeightedVolterraLinearOperator
import ExtensionPrinciple.Proofs.SmallMassWeightedVolterraPositivity
import ExtensionPrinciple.Proofs.SmallNormPositiveResolvent

/-! Construction of the unique source unit resolvent W, latest TeX1299–1306.
Positivity and both pointwise bounds are derived, never assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_smallMassVolterra_unit_solution_exists_unique
    {ui κ K δ : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let b0 := 32*M
    letI : CompactSpace (smallMassVolterraRegion ui F C K b0) :=
      isCompact_iff_compactSpace.mp (smallMassVolterraRegion_isCompact hSource hC hK)
    ∃ W : C(smallMassVolterraRegion ui F C K b0,ℝ),
      W = ContinuousMap.const _ 1 + smallMassWeightedVolterraContinuousMap hSource hC hK
        (by dsimp [b0,M]; positivity) 0 W ∧
      (∀ p, 1 ≤ W p ∧ W p ≤ 2) ∧
      ∀ W' : C(smallMassVolterraRegion ui F C K b0,ℝ),
        W' = ContinuousMap.const _ 1 + smallMassWeightedVolterraContinuousMap hSource hC hK
          (by dsimp [b0,M]; positivity) 0 W' → W' = W := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  letI : CompactSpace S :=
    isCompact_iff_compactSpace.mp (smallMassVolterraRegion_isCompact hSource hC hK)
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  let A : C(S,ℝ) →L[ℝ] C(S,ℝ) :=
    smallMassWeightedVolterraLinearOperator hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation (Or.inl rfl)
  have hA : ‖A‖ ≤ (1:ℝ)/3 :=
    smallMassWeightedVolterraLinearOperator_norm_le hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation (Or.inl rfl)
  have hAction : ∀ f : C(S,ℝ), A f =
      smallMassWeightedVolterraContinuousMap hSource hC hK hb0 0 f := by
    intro f
    exact smallMassWeightedVolterraLinearOperator_apply hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation (Or.inl rfl) f
  have hPositive : ∀ f : C(S,ℝ), (∀ p, 0 ≤ f p) → ∀ p, 0 ≤ A f p := by
    intro f hf p
    rw [hAction f]
    exact source_smallMassWeightedVolterraContinuousMap_nonneg (q := 0)
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation f hf p
  let one : C(S,ℝ) := ContinuousMap.const S 1
  have hOneNonneg : ∀ p, 0 ≤ one p := fun p => by norm_num [one]
  have hOneNorm : ‖one‖ ≤ 1 :=
    (ContinuousMap.norm_le _ (by norm_num)).mpr (fun p => by norm_num [one])
  obtain ⟨W,hEquation,hNorm,hLower,hUnique⟩ :=
    smallNorm_positive_resolvent_exists_unique A hA hPositive one hOneNonneg
  change ∃ W : C(S,ℝ),
    W = one + smallMassWeightedVolterraContinuousMap hSource hC hK hb0 0 W ∧
    (∀ p, 1 ≤ W p ∧ W p ≤ 2) ∧ ∀ W' : C(S,ℝ),
      W' = one + smallMassWeightedVolterraContinuousMap hSource hC hK hb0 0 W' → W' = W
  refine ⟨W,?_,?_,?_⟩
  · simpa only [hAction W] using hEquation
  · intro p
    have hLowerValue : 1 ≤ W p := hLower p
    have hPoint : |W p| ≤ ‖W‖ := W.norm_coe_le_norm p
    have hUpperNorm : ‖W‖ ≤ 2 := hNorm.trans (by linarith only [hOneNorm])
    exact ⟨hLowerValue,(le_abs_self (W p)).trans (hPoint.trans hUpperNorm)⟩
  · intro W' hW'
    apply hUnique W'
    simpa only [hAction W'] using hW'

end ExtensionPrinciple.Proofs
