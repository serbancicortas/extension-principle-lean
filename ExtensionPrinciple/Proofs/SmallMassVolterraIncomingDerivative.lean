import ExtensionPrinciple.Proofs.SmallMassVolterraUnitResolvent
import ExtensionPrinciple.Proofs.ClosedRegionVolterraIncomingDerivative
import ExtensionPrinciple.Proofs.SmallMassVolterraRegularity

/-! Incoming derivative of the constructed source W, latest TeX1307–1312.
The integral equation and closed-slice conditions are internally discharged. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_smallMassVolterraUnitResolvent_incoming_derivative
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
    let S := smallMassVolterraRegion ui F C K b0
    let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
    let We := closedRegionContinuousExtension
      (smallMassVolterraRegion_isCompact hSource hC hK).isClosed W
    ∀ p ∈ S, HasDerivWithinAt (fun x => We (p.1,x))
      (-(∫ σ in p.2..p.1, radiusCylinderChartWavePotential F C σ p.2 * We (σ,p.2)))
      {x | (p.1,x) ∈ S} p.2 := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let We := closedRegionContinuousExtension hClosed W
  let V : Point → ℝ := fun p => radiusCylinderChartWavePotential F C p.1 p.2
  let H : Point → ℝ := fun p => V p*We p
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) hSource hC hb0 c
  have hV : ContinuousOn V S := hFields.2.2.2.2.1
  have hH : ContinuousOn H S := hV.mul We.continuous.continuousOn
  have hOrder : ∀ p ∈ S, p.2 ≤ p.1 := by
    intro p hp
    exact ((radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
      hSource hC p.1 p.2).mp hp.1).2.2
  have hPoints : ∀ p ∈ S, ∀ σ ∈ Set.Icc p.2 p.1,
      ∀ z ∈ Set.Icc p.2 σ, (σ,z) ∈ S := by
    intro p hp σ hσ z hz
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp hσ hz).1
  have hSpec := smallMassVolterraUnitResolvent_spec hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
  change W = ContinuousMap.const _ 1 +
    smallMassWeightedVolterraContinuousMap hSource hC hK hb0 0 W ∧
    (∀ p, 1 ≤ W p ∧ W p ≤ 2) ∧
    (∀ W' : C(S,ℝ), W' = ContinuousMap.const _ 1 +
      smallMassWeightedVolterraContinuousMap hSource hC hK hb0 0 W' → W' = W) at hSpec
  have hEquation : ∀ p ∈ S,
      We p = 1 + sidewaysVolterraOperator (fun _ => 1) H p.1 p.2 := by
    intro p hp
    have hValue := congrArg (fun f : C(S,ℝ) => f ⟨p,hp⟩) hSpec.1
    change W ⟨p,hp⟩ = 1 + smallMassWeightedVolterraContinuousMap hSource hC hK hb0 0 W ⟨p,hp⟩ at hValue
    rw [smallMassWeightedVolterraContinuousMap_apply] at hValue
    norm_num only [neg_zero,Real.rpow_zero,one_mul] at hValue
    have hWe : We p = W ⟨p,hp⟩ :=
      closedRegionContinuousExtension_apply_eq hClosed W p hp
    rw [hWe]
    simpa only [sidewaysVolterraOperator,one_mul,H,V] using hValue
  change ∀ p ∈ S, HasDerivWithinAt (fun x => We (p.1,x))
    (-(∫ σ in p.2..p.1, V (σ,p.2)*We (σ,p.2))) {x | (p.1,x) ∈ S} p.2
  intro p hp
  exact closedRegion_volterra_solution_incoming_derivative hClosed hH hOrder hPoints hEquation hp

end ExtensionPrinciple.Proofs
