import ExtensionPrinciple.Proofs.SmallMassWeightedVolterraLinearOperator
import ExtensionPrinciple.Proofs.SmallNormResolvent

/-! Actual source weighted resolvent existence and uniqueness, latest TeX1284–1305.
The norm estimate is produced internally, never a source premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_smallMassWeightedVolterra_resolvent_exists_unique
    {ui κ K δ q : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    (hq : q = 0 ∨ q = (1:ℝ)/2 ∨ q = -(1:ℝ)/2) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let b0 := 32*M
    letI : CompactSpace (smallMassVolterraRegion ui F C K b0) :=
      isCompact_iff_compactSpace.mp (smallMassVolterraRegion_isCompact hSource hC hK)
    ∀ g : C(smallMassVolterraRegion ui F C K b0,ℝ),
      ∃ f : C(smallMassVolterraRegion ui F C K b0,ℝ),
        f = g + smallMassWeightedVolterraContinuousMap hSource hC hK
          (by dsimp [b0,M]; positivity) q f ∧ ‖f‖ ≤ 2*‖g‖ ∧
        ∀ f' : C(smallMassVolterraRegion ui F C K b0,ℝ),
          f' = g + smallMassWeightedVolterraContinuousMap hSource hC hK
            (by dsimp [b0,M]; positivity) q f' → f' = f := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  letI : CompactSpace S :=
    isCompact_iff_compactSpace.mp (smallMassVolterraRegion_isCompact hSource hC hK)
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  let A : C(S,ℝ) →L[ℝ] C(S,ℝ) :=
    smallMassWeightedVolterraLinearOperator hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation hq
  have hA : ‖A‖ ≤ (1:ℝ)/3 :=
    smallMassWeightedVolterraLinearOperator_norm_le hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation hq
  change ∀ g : C(S,ℝ), ∃ f : C(S,ℝ),
    f = g + smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q f ∧
      ‖f‖ ≤ 2*‖g‖ ∧ ∀ f' : C(S,ℝ),
        f' = g + smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q f' → f' = f
  intro g
  obtain ⟨f,hEq,hNorm,hUnique⟩ := smallNorm_resolvent_exists_unique A hA g
  have hAction : ∀ f : C(S,ℝ), A f =
      smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q f := by
    intro f
    exact smallMassWeightedVolterraLinearOperator_apply hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation hq f
  refine ⟨f,?_,hNorm,?_⟩
  · simpa only [hAction f] using hEq
  · intro f' hf'
    apply hUnique f'
    simpa only [hAction f'] using hf'

end ExtensionPrinciple.Proofs
