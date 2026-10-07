import ExtensionPrinciple.Proofs.SmallMassWeightedVolterraPointwiseNorm

/-! The uniform C(S) contraction bound, latest TeX1284–1288.
The actual source pointwise estimate supplies every norm bound; no operator
norm or compactness is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_smallMassWeightedVolterraContinuousMap_norm_bound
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
      ‖smallMassWeightedVolterraContinuousMap hSource hC hK
          (by dsimp [b0,M]; positivity) q g‖ ≤ (1:ℝ)/3*‖g‖ := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  letI : CompactSpace S :=
    isCompact_iff_compactSpace.mp (smallMassVolterraRegion_isCompact hSource hC hK)
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hPointwise := source_smallMassWeightedVolterraContinuousMap_pointwise_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hq
  change ∀ (g : C(S,ℝ)) (p : S),
    |smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q g p| ≤
      (1:ℝ)/3*‖g‖ at hPointwise
  change ∀ g : C(S,ℝ),
    ‖smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q g‖ ≤ (1:ℝ)/3*‖g‖
  intro g
  exact (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg g))).mpr
    (fun p => hPointwise g p)

end ExtensionPrinciple.Proofs
