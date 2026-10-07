import ExtensionPrinciple.Proofs.SmallMassVolterraOutgoingDerivativeError
import ExtensionPrinciple.Proofs.SmallMassVolterraOutgoingDerivative
import ExtensionPrinciple.Proofs.SidewaysChartFirstDerivatives
import ExtensionPrinciple.Proofs.SidewaysChartBoundary

/-! The actual outgoing scalar and resolvent derivatives, together with the
source boundary derivative and the outgoing error estimate. Latest TeX
1342–1348 and 1367–1373. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The outgoing scalar derivative, resolvent derivative, positive resolvent
integral, boundary derivative, and error estimate hold together at each
certified point of the actual small-mass region. -/
theorem source_smallMassVolterraRegion_outgoing_decomposition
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
    let E := Internal.boundaryObservation F C c C.a0 C.a1
    let S := smallMassVolterraRegion ui F C K (32*M)
    let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation
    let We := closedRegionContinuousExtension
      (smallMassVolterraRegion_isCompact hSource hC hK).isClosed W
    let Ws := ∫ z in t..s,
      radiusCylinderChartWavePotential F C s z * We (s,z)
    let β := radiusCylinderChartShiftedScalarS F C c s s +
      radiusCylinderChartRadialBoundary F C c s
    HasDerivWithinAt (fun x => radiusCylinderChartShiftedScalar F C c x t)
      (radiusCylinderChartShiftedScalarS F C c s t)
      {x | (x,t) ∈ S} s ∧
    HasDerivWithinAt (fun x => We (x,t)) Ws {x | (x,t) ∈ S} s ∧
    0 ≤ Ws ∧ Ws ≤ 4*M/(radiusCylinderChartRadius F C s t)^2 ∧
    HasDerivWithinAt (radiusCylinderChartShiftedBoundary F C c) β
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) s ∧
    |radiusCylinderChartShiftedScalarS F C c s t - β +
        radiusCylinderChartRadialBoundary F C c s| ≤
      smallMassVolterraOutgoingErrorConstant K *
        (M*|radiusCylinderBoundaryCoefficient F C c s|/
          (radiusCylinderChartRadius F C s t)^2 +
          M*Real.sqrt E*(radiusCylinderChartRadius F C s t)^(-(3:ℝ)/2)) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let S := smallMassVolterraRegion ui F C K (32*M)
  let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let We := closedRegionContinuousExtension
    (smallMassVolterraRegion_isCompact hSource hC hK).isClosed W
  let Ws := ∫ z in t..s,
    radiusCylinderChartWavePotential F C s z * We (s,z)
  let β := radiusCylinderChartShiftedScalarS F C c s s +
    radiusCylinderChartRadialBoundary F C c s
  change HasDerivWithinAt (fun x => radiusCylinderChartShiftedScalar F C c x t)
      (radiusCylinderChartShiftedScalarS F C c s t)
      {x | (x,t) ∈ S} s ∧
    HasDerivWithinAt (fun x => We (x,t)) Ws {x | (x,t) ∈ S} s ∧
    0 ≤ Ws ∧ Ws ≤ 4*M/(radiusCylinderChartRadius F C s t)^2 ∧
    HasDerivWithinAt (radiusCylinderChartShiftedBoundary F C c) β
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) s ∧
    |radiusCylinderChartShiftedScalarS F C c s t - β +
        radiusCylinderChartRadialBoundary F C c s| ≤
      smallMassVolterraOutgoingErrorConstant K *
        (M*|radiusCylinderBoundaryCoefficient F C c s|/
          (radiusCylinderChartRadius F C s t)^2 +
          M*Real.sqrt E*(radiusCylinderChartRadius F C s t)^(-(3:ℝ)/2))

  have hChart :=
    (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hp.1
  have hb0 : 0 < 32*M := by dsimp [M]; positivity
  have hFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) (b0 := 32*M) hSource hC hb0 c
  have hOff : radiusCylinderChartInverse F C (s,t) ∈ (originalTriangle ui).offAxis :=
    hFields.2.1 (s,t) hp
  have hColumnSubset : {x | (x,t) ∈ S} ⊆
      radiusCylinderChartUSlice (originalTriangle ui) F C t := by
    intro x hx
    change (x,t) ∈ radiusCylinderChartPoints (originalTriangle ui) F C
    exact hx.1
  have hScalar :=
    (radiusCylinder_chartShiftedScalar_partialDerivatives hSource hC c s t
      hp.1 hOff).1.mono hColumnSubset

  have hResolventDerivative :=
    source_smallMassVolterraUnitResolvent_outgoing_derivative
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
  have hWeDerivative := hResolventDerivative (s,t) hp
  have hResolventBound := source_radiusCylinder_small_observation_outgoing_resolvent_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  change 0 ≤ Ws ∧ Ws ≤ 4*M/(radiusCylinderChartRadius F C s t)^2 at hResolventBound

  have hBoundary :=
    (radiusCylinder_chart_sideways_boundary hSource hC c hChart.1).2.2
  have hError := source_smallMassVolterraRegion_outgoing_derivative_error
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  change HasDerivWithinAt (radiusCylinderChartShiftedBoundary F C c) β
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) s ∧
    |radiusCylinderChartShiftedScalarS F C c s t - β +
        radiusCylinderChartRadialBoundary F C c s| ≤
      smallMassVolterraOutgoingErrorConstant K *
        (M*|radiusCylinderBoundaryCoefficient F C c s|/
          (radiusCylinderChartRadius F C s t)^2 +
          M*Real.sqrt E*(radiusCylinderChartRadius F C s t)^(-(3:ℝ)/2)) at hError

  refine ⟨hScalar, ?_⟩
  refine ⟨hWeDerivative, ?_⟩
  exact ⟨hResolventBound.1, hResolventBound.2, hBoundary, hError.2⟩

end ExtensionPrinciple.Proofs
