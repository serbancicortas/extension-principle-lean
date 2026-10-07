import ExtensionPrinciple.Proofs.SmallMassWeightedVolterraLinearity
import ExtensionPrinciple.Proofs.SmallMassWeightedVolterraNorm

/-! The concrete source-produced weighted Volterra action as a bounded
continuous linear operator, latest TeX1284–1305. Compactness is derived from
the actual source region and the operator norm bound from the pointwise
contraction estimate. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The source weighted Volterra action is a continuous linear operator on
the actual compact source region. Its norm is bounded by `1/3`. -/
def smallMassWeightedVolterraLinearOperator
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
    C(smallMassVolterraRegion ui F C K b0,ℝ) →L[ℝ]
      C(smallMassVolterraRegion ui F C K b0,ℝ) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  letI : CompactSpace S :=
    isCompact_iff_compactSpace.mp (smallMassVolterraRegion_isCompact hSource hC hK)
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hBound := source_smallMassWeightedVolterraContinuousMap_norm_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hq
  have hLinearBound : ∀ f : C(S,ℝ),
      ‖smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q f‖ ≤
        ((1:ℝ)/3)*‖f‖ := by
    intro f
    exact hBound f
  let L : C(S,ℝ) →ₗ[ℝ] C(S,ℝ) :=
    { toFun := smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q
      map_add' := fun f g =>
        smallMassWeightedVolterraContinuousMap_add hSource hC hK hb0 q f g
      map_smul' := fun a f =>
        smallMassWeightedVolterraContinuousMap_smul hSource hC hK hb0 q a f }
  exact L.mkContinuous ((1:ℝ)/3) hLinearBound

/-- The continuous linear operator acts by the concrete source formula. -/
theorem smallMassWeightedVolterraLinearOperator_apply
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
    (hq : q = 0 ∨ q = (1:ℝ)/2 ∨ q = -(1:ℝ)/2)
    (f : C(smallMassVolterraRegion ui F C K
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)),ℝ)) :
    smallMassWeightedVolterraLinearOperator hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation hq f =
    smallMassWeightedVolterraContinuousMap hSource hC hK
      (by positivity) q f := by
  rfl

/-- The operator norm is at most `1/3`, as required for the source
contraction argument. -/
theorem smallMassWeightedVolterraLinearOperator_norm_le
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
    ‖smallMassWeightedVolterraLinearOperator hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation hq‖ ≤ (1:ℝ)/3 := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  letI : CompactSpace S :=
    isCompact_iff_compactSpace.mp (smallMassVolterraRegion_isCompact hSource hC hK)
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hBound := source_smallMassWeightedVolterraContinuousMap_norm_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hq
  change ‖smallMassWeightedVolterraLinearOperator hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation hq‖ ≤ (1:ℝ)/3
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  change ‖smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q f‖ ≤
    (1:ℝ)/3*‖f‖
  exact hBound f

end ExtensionPrinciple.Proofs
