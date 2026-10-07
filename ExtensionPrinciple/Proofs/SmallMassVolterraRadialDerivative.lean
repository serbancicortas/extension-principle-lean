import ExtensionPrinciple.Proofs.CylinderRadialCoordinateCalculus
import ExtensionPrinciple.Proofs.ClosedCoordinatePullbackDerivative
import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingDerivative

/-! Actual radial-coordinate derivative of the constructed W, latest
TeX1313–1319. The inverse is consumed only on the radius image of the
certified source row; every coordinate-calculus premise is proved internally. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_smallMassVolterraUnitResolvent_radial_derivative
    {ui κ K δ s t : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let S := smallMassVolterraRegion ui F C K (32*M)
    let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation
    let We := closedRegionContinuousExtension
      (smallMassVolterraRegion_isCompact hSource hC hK).isClosed W
    let γ := radiusCylinderChartAxisTime F C s
    let row := radiusCylinderChartRadius F C s
    let rate := fun x => radiusCylinderIncomingRate F C
      (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C x)
    ∀ ht : (s,t) ∈ S,
      HasDerivWithinAt
        (fun r => We (s,closedIntervalCoordinateInverse γ s row r))
        ((-(∫ σ in t..s,
          radiusCylinderChartWavePotential F C σ t*We (σ,t)))/rate t)
        (row '' {x | (s,x) ∈ S}) (row t) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let S := smallMassVolterraRegion ui F C K (32*M)
  let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let We := closedRegionContinuousExtension
    (smallMassVolterraRegion_isCompact hSource hC hK).isClosed W
  let γ := radiusCylinderChartAxisTime F C s
  let row := radiusCylinderChartRadius F C s
  let rate := fun x => radiusCylinderIncomingRate F C
    (radiusCylinderOutgoingTimeInverse F C s)
    (radiusCylinderIncomingTimeInverse F C x)
  change ∀ ht : (s,t) ∈ S, HasDerivWithinAt
    (fun r => We (s,closedIntervalCoordinateInverse γ s row r))
    ((-(∫ σ in t..s, radiusCylinderChartWavePotential F C σ t*We (σ,t)))/rate t)
    (row '' {x | (s,x) ∈ S}) (row t)
  intro ht
  have hChart := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
    hSource hC s t).mp ht.1
  have hRow := radiusCylinder_chart_radial_coordinate_calculus hSource hC hChart.1
  rcases hRow with ⟨hγ,_hZero,_hEnd,hContinuous,hStrict,hDeriv,hRate⟩
  have hSubset : {x | (s,x) ∈ S} ⊆ Set.Icc γ s := by
    intro x hx
    have hPoint := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
      hSource hC s x).mp hx.1
    exact ⟨hPoint.2.1,hPoint.2.2⟩
  have hIncoming := source_smallMassVolterraUnitResolvent_incoming_derivative
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation (s,t) ht
  exact closedIntervalCoordinateInverse_pullback_derivative hγ hContinuous hStrict
    (fun x hx => (hDeriv x hx).1) hRate
    (fun x hx => ne_of_gt (hDeriv x hx).2) hSubset ht hIncoming

end ExtensionPrinciple.Proofs
