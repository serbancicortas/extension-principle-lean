import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingRadialError
import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingScalarDerivative
import ExtensionPrinciple.Proofs.SmallMassVolterraRadialDerivative
import ExtensionPrinciple.Proofs.SmallMassVolterraScalarRadialValue

/-! Actual incoming radial decomposition with both within-derivative
characterizations, latest TeX1342–1366. Scalar and resolvent derivatives use
the same certified radius-image carrier. The physical scalar identities are
proved source identities, and the quantitative constant is K-only. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_smallMassVolterraRegion_incoming_radial_decomposition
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
    let γ := radiusCylinderChartAxisTime F C s
    let row := radiusCylinderChartRadius F C s
    let u := radiusCylinderOutgoingTimeInverse F C s
    let v := radiusCylinderIncomingTimeInverse F C t
    let d := radiusCylinderIncomingRate F C u v
    let ψr := radiusCylinderChartShiftedScalarT F C c s t/d
    let Wr := -(∫ σ in t..s, radiusCylinderChartWavePotential F C σ t*We (σ,t))/d
    HasDerivWithinAt
      (fun x => radiusCylinderChartShiftedScalar F C c s
        (closedIntervalCoordinateInverse γ s row x))
      ψr (row '' {x | (s,x) ∈ S}) (row t) ∧
    HasDerivWithinAt (fun x => We (s,closedIntervalCoordinateInverse γ s row x))
      Wr (row '' {x | (s,x) ∈ S}) (row t) ∧
    ψr = alphaRatio F u v-c ∧
    ψr-radiusCylinderChartShiftedScalar F C c s t/row t = F.theta u v/F.lambda u v ∧
    |ψr-radiusCylinderChartRadialBoundary F C c t/d-
      radiusCylinderBoundaryCoefficient F C c s*Wr| ≤
      smallMassVolterraIncomingDerivativeConstant K*M*Real.sqrt E*
        (row t)^(-(3:ℝ)/2) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let S := smallMassVolterraRegion ui F C K b0
  let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let We := closedRegionContinuousExtension
    (smallMassVolterraRegion_isCompact hSource hC hK).isClosed W
  let γ := radiusCylinderChartAxisTime F C s
  let row := radiusCylinderChartRadius F C s
  let u := radiusCylinderOutgoingTimeInverse F C s
  let v := radiusCylinderIncomingTimeInverse F C t
  let d := radiusCylinderIncomingRate F C u v
  let ψr := radiusCylinderChartShiftedScalarT F C c s t/d
  let Wr := -(∫ σ in t..s, radiusCylinderChartWavePotential F C σ t*We (σ,t))/d
  change HasDerivWithinAt
      (fun x => radiusCylinderChartShiftedScalar F C c s
        (closedIntervalCoordinateInverse γ s row x))
      ψr (row '' {x | (s,x) ∈ S}) (row t) ∧
    HasDerivWithinAt (fun x => We (s,closedIntervalCoordinateInverse γ s row x))
      Wr (row '' {x | (s,x) ∈ S}) (row t) ∧
    ψr = alphaRatio F u v-c ∧
    ψr-radiusCylinderChartShiftedScalar F C c s t/row t = F.theta u v/F.lambda u v ∧
    |ψr-radiusCylinderChartRadialBoundary F C c t/d-
      radiusCylinderBoundaryCoefficient F C c s*Wr| ≤
      smallMassVolterraIncomingDerivativeConstant K*M*Real.sqrt E*(row t)^(-(3:ℝ)/2)
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := mul_pos (by norm_num) hM
  have hScalar := source_smallMassVolterraRegion_shiftedScalar_radial_derivative
    hSource hC hK hb0 c hp
  have hChart := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
    hSource hC s t).mp hp.1
  have hTIntegral := source_smallMassVolterraRegion_T_integral
    hSource hC hK hb0 c hp
  have htNonneg : 0 ≤ t :=
    (mul_nonneg (zero_le_one.trans hK) hC.2.1.le).trans hp.2.1
  have htUpper : t ≤ radiusCylinderBoundaryTime F C C.a1 :=
    hChart.2.2.trans hChart.1.2
  have hBoundary := radiusCylinder_chart_sideways_boundary hSource hC c
    ⟨htNonneg,htUpper⟩
  rw [hBoundary.2.1] at hTIntegral
  change HasDerivWithinAt
      (fun x => radiusCylinderChartShiftedScalar F C c s
        (closedIntervalCoordinateInverse γ s row x))
      ((radiusCylinderChartRadialBoundary F C c t-
        ∫ σ in t..s, radiusCylinderChartWavePotential F C σ t*
          radiusCylinderChartShiftedScalar F C c σ t)/d)
      (row '' {x | (s,x) ∈ S}) (row t) at hScalar
  rw [← hTIntegral] at hScalar
  have hW := source_smallMassVolterraUnitResolvent_radial_derivative
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hPhysical := source_smallMassVolterraRegion_scalar_radial_value
    (K := K) hSource hC hb0 c hp
  have hEstimate := source_smallMassVolterraRegion_incoming_radial_error_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  exact ⟨hScalar,hW,hPhysical.1,hPhysical.2,hEstimate⟩

end ExtensionPrinciple.Proofs
