import ExtensionPrinciple.Proofs.SmallMassVolterraUnitSolution

/-! The uniquely constructed source unit resolvent W, latest TeX1299–1306.
The chosen object comes from proved existence and uniqueness; its full
fixed-point characterization, bounds and uniqueness are proved below. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The unique solution of the actual source unit Volterra equation. -/
def smallMassVolterraUnitResolvent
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
    C(smallMassVolterraRegion ui F C K
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)),ℝ) :=
  Classical.choose (source_smallMassVolterra_unit_solution_exists_unique hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation)

/-- Complete characterization and uniqueness of the constructed W. -/
theorem smallMassVolterraUnitResolvent_spec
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
    let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
    W = ContinuousMap.const _ 1 + smallMassWeightedVolterraContinuousMap hSource hC hK
      (by positivity) 0 W ∧
    (∀ p, 1 ≤ W p ∧ W p ≤ 2) ∧
    ∀ W' : C(smallMassVolterraRegion ui F C K
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)),ℝ),
      W' = ContinuousMap.const _ 1 + smallMassWeightedVolterraContinuousMap hSource hC hK
        (by positivity) 0 W' → W' = W := by
  exact Classical.choose_spec
    (source_smallMassVolterra_unit_solution_exists_unique hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation)

end ExtensionPrinciple.Proofs
