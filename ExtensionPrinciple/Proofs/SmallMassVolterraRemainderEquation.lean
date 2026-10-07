import ExtensionPrinciple.Proofs.ClosedRegionVolterraRemainderEquation
import ExtensionPrinciple.Proofs.ClosedRegionVolterraCongruence
import ExtensionPrinciple.Proofs.SmallMassVolterraRemainder
import ExtensionPrinciple.Proofs.SmallMassVolterraChargeIdentity
import ExtensionPrinciple.Proofs.SmallMassVolterraRegularity
import ExtensionPrinciple.Proofs.SmallMassVolterraInvariance
import ExtensionPrinciple.Proofs.SmallMassWeightedVolterraMap
import ExtensionPrinciple.Proofs.SmallMassVolterraUnitResolvent

/-! Exact remainder equation on the actual small-observation source region,
latest TeX 1327–1333. The scalar equation, W fixed point, and all
continuity/integration-domain facts are produced from the source. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_smallMassVolterraRegion_remainder_equation
    {ui κ K δ s t : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    (hp : (s,t) ∈ smallMassVolterraRegion ui F C K
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0))) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let b0 := 32*M
    let S := smallMassVolterraRegion ui F C K b0
    let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation
    let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
    let We := closedRegionContinuousExtension hClosed W
    let Rem := smallMassVolterraRemainder hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation
    let Re := closedRegionContinuousExtension hClosed Rem
    let V : Point → ℝ := fun q => radiusCylinderChartWavePotential F C q.1 q.2
    let a : Point → ℝ := fun q => radiusCylinderBoundaryCoefficient F C c q.1
    let D : Point → ℝ := fun q =>
      ∫ σ in radiusCylinderChartAxisTime F C q.1..q.2,
        radiusCylinderChartRadialBoundary F C c σ
    Re (s,t) - sidewaysVolterraOperator V Re s t =
      sidewaysVolterraOperator V
        (fun q => D q+(a q-a (s,t))*We q) s t := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let We := closedRegionContinuousExtension hClosed W
  let Rem := smallMassVolterraRemainder hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let Re := closedRegionContinuousExtension hClosed Rem
  let V : Point → ℝ := fun q => radiusCylinderChartWavePotential F C q.1 q.2
  let f : Point → ℝ := fun q => radiusCylinderChartShiftedScalar F C c q.1 q.2
  let a : Point → ℝ := fun q => radiusCylinderBoundaryCoefficient F C c q.1
  let D : Point → ℝ := fun q =>
    ∫ σ in radiusCylinderChartAxisTime F C q.1..q.2,
      radiusCylinderChartRadialBoundary F C c σ
  let Rsrc : Point → ℝ := fun q => f q-a q*We q-D q
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) hSource hC hb0 c
  have hBoundary :=
    source_smallMassVolterraRegion_charge_and_radialPrimitive_continuousOn
      hSource hC hGeometry hK hb0 c
  have hV : ContinuousOn V S := by
    change ContinuousOn
      (fun q : Point => radiusCylinderChartWavePotential F C q.1 q.2) S
    exact hFields.2.2.2.2.1
  have hf : ContinuousOn f S := by
    change ContinuousOn
      (fun q : Point => radiusCylinderChartShiftedScalar F C c q.1 q.2) S
    exact hFields.2.2.2.1
  have hw : ContinuousOn We S := We.continuous.continuousOn
  have ha : ContinuousOn a S := by
    change ContinuousOn
      (fun q : Point => radiusCylinderBoundaryCoefficient F C c q.1) S
    exact hBoundary.1
  have hD : ContinuousOn D S := by
    change ContinuousOn (fun q : Point =>
      ∫ σ in radiusCylinderChartAxisTime F C q.1..q.2,
        radiusCylinderChartRadialBoundary F C c σ) S
    exact hBoundary.2
  have hChart :=
    (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hp.1
  have hts : t ≤ s := hChart.2.2
  have hPoints : ∀ σ ∈ Set.Icc t s, ∀ z ∈ Set.Icc t σ, (σ,z) ∈ S := by
    intro σ hσ z hz
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp hσ hz).1
  have hSourceEquation :
      f (s,t) = a (s,t)+D (s,t)+sidewaysVolterraOperator V f s t := by
    simpa only [f,a,D,V] using
      source_smallMassVolterraRegion_boundaryCoefficient_identity
        hSource hC hGeometry hK hb0 c hp
  have hUnitSpec := smallMassVolterraUnitResolvent_spec
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
  change W = ContinuousMap.const _ 1 +
      smallMassWeightedVolterraContinuousMap hSource hC hK hb0 0 W ∧
    (∀ p, 1 ≤ W p ∧ W p ≤ 2) ∧
    (∀ W' : C(S,ℝ), W' = ContinuousMap.const _ 1 +
      smallMassWeightedVolterraContinuousMap hSource hC hK hb0 0 W' → W' = W)
    at hUnitSpec
  have hUnitEquation : We (s,t) = 1+sidewaysVolterraOperator V We s t := by
    have hValue := congrArg (fun g : C(S,ℝ) => g ⟨(s,t),hp⟩) hUnitSpec.1
    change W ⟨(s,t),hp⟩ = 1+
      smallMassWeightedVolterraContinuousMap hSource hC hK hb0 0 W ⟨(s,t),hp⟩ at hValue
    rw [smallMassWeightedVolterraContinuousMap_apply] at hValue
    norm_num only [neg_zero,Real.rpow_zero,one_mul] at hValue
    have hWeValue : We (s,t) = W ⟨(s,t),hp⟩ :=
      closedRegionContinuousExtension_apply_eq hClosed W (s,t) hp
    rw [← hWeValue] at hValue
    simpa only [V] using hValue
  have hGeneric := closedRegion_volterra_remainder_equation hClosed hV hf hw ha hD
    hts hPoints hSourceEquation hUnitEquation
  have hReAgree : ∀ q ∈ S, Re q = Rsrc q := by
    intro q hq
    have hReValue : Re q = Rem ⟨q,hq⟩ :=
      closedRegionContinuousExtension_apply_eq hClosed Rem q hq
    rw [hReValue]
    have hRemValue := smallMassVolterraRemainder_apply
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation ⟨q,hq⟩
    simpa only [Rem,f,a,D,We] using hRemValue
  have hOperatorAgree := closedRegion_sidewaysVolterraOperator_congr (K := V)
    hts hPoints hReAgree
  change Rsrc (s,t)-sidewaysVolterraOperator V Rsrc s t =
    sidewaysVolterraOperator V (fun q => D q+(a q-a (s,t))*We q) s t at hGeneric
  calc
    Re (s,t)-sidewaysVolterraOperator V Re s t =
        Rsrc (s,t)-sidewaysVolterraOperator V Rsrc s t := by
      rw [hReAgree (s,t) hp,hOperatorAgree]
    _ = sidewaysVolterraOperator V
        (fun q => D q+(a q-a (s,t))*We q) s t := hGeneric

end ExtensionPrinciple.Proofs
