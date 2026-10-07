import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingErrorIdentity
import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingPrimitiveBound
import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingChargeBound
import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingRemainderAbsorption
import ExtensionPrinciple.Proofs.SmallMassVolterraBoundaryContinuity
import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingWaveIntegral
import ExtensionPrinciple.Proofs.SmallMassVolterraRegularity
import ExtensionPrinciple.Proofs.SidewaysChartBoundary
import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation

/-! The incoming error estimate obtained from the original scalar integral
identity, latest TeX1352–1366. Each primitive, charge, and remainder integral
is bounded by its proved source consumer; interval integrability is derived
on the actual certified column. No remainder inequality is differentiated. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_smallMassVolterraRegion_incoming_error_bound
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
    let ψ : Point → ℝ := fun q => radiusCylinderChartShiftedScalar F C c q.1 q.2
    let a : ℝ → ℝ := radiusCylinderBoundaryCoefficient F C c
    let D : Point → ℝ := fun q =>
      ∫ σ in radiusCylinderChartAxisTime F C q.1..q.2,
        radiusCylinderChartRadialBoundary F C c σ
    let E := Internal.boundaryObservation F C c C.a0 C.a1
    let H := Real.sqrt (K*E)
    let J := Real.sqrt (3*(1+K)*E)
    let B := (32/3:ℝ)*H+16*Real.sqrt 2*J
    |radiusCylinderChartShiftedScalarT F C c s t -
        radiusCylinderChartRadialBoundary F C c t +
        a s * (∫ σ in t..s, V (σ,t)*We (σ,t))| ≤
      M*((16/3:ℝ)*H+(32/3:ℝ)*Real.sqrt 2*J+(1/5:ℝ)*B)*
        (radiusCylinderChartRadius F C s t)^(-(3:ℝ)/2) := by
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
  let ψ : Point → ℝ := fun q => radiusCylinderChartShiftedScalar F C c q.1 q.2
  let R := radiusCylinderChartRadialBoundary F C c
  let a : ℝ → ℝ := radiusCylinderBoundaryCoefficient F C c
  let D : Point → ℝ := fun q =>
    ∫ σ in radiusCylinderChartAxisTime F C q.1..q.2,
      radiusCylinderChartRadialBoundary F C c σ
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let H := Real.sqrt (K*E)
  let J := Real.sqrt (3*(1+K)*E)
  let B := (32/3:ℝ)*H+16*Real.sqrt 2*J
  let r := radiusCylinderChartRadius F C s t
  change |radiusCylinderChartShiftedScalarT F C c s t -
      radiusCylinderChartRadialBoundary F C c t +
      a s*(∫ σ in t..s, V (σ,t)*We (σ,t))| ≤
    M*((16/3:ℝ)*H+(32/3:ℝ)*Real.sqrt 2*J+(1/5:ℝ)*B)*r^(-(3:ℝ)/2)

  have hM : 0 < M := by dsimp [M]; positivity
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) hSource hC hb0 c
  have hBoundary := source_smallMassVolterraRegion_charge_and_radialPrimitive_continuousOn
    hSource hC hGeometry hK hb0 c
  have hV : ContinuousOn V S := by
    simpa only [V] using hFields.2.2.2.2.1
  have hPsi : ContinuousOn ψ S := by
    simpa only [ψ] using hFields.2.2.2.1
  have hA : ContinuousOn (fun q : Point => a q.1) S := by
    simpa only [a] using hBoundary.1
  have hD : ContinuousOn D S := by
    simpa only [D] using hBoundary.2
  have hWe : ContinuousOn We S := We.continuous.continuousOn
  have hRe : ContinuousOn Re S := Re.continuous.continuousOn
  have hChart :=
    (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hp.1
  have hts : t ≤ s := hChart.2.2
  have hPoints : ∀ σ ∈ Set.Icc t s, (σ,t) ∈ S := by
    intro σ hσ
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp hσ
      ⟨le_rfl,hσ.1⟩).1
  let line : ℝ → Point := fun σ => (σ,t)
  have hLine : ContinuousOn line (Set.Icc t s) := continuousOn_id.prodMk continuousOn_const
  have hVLine : ContinuousOn (fun σ => V (σ,t)) (Set.Icc t s) :=
    hV.comp hLine hPoints
  have hPsiLine : ContinuousOn (fun σ => ψ (σ,t)) (Set.Icc t s) :=
    hPsi.comp hLine hPoints
  have hWeLine : ContinuousOn (fun σ => We (σ,t)) (Set.Icc t s) :=
    hWe.comp hLine hPoints
  have hReLine : ContinuousOn (fun σ => Re (σ,t)) (Set.Icc t s) :=
    hRe.comp hLine hPoints
  have hALine : ContinuousOn a (Set.Icc t s) :=
    hA.comp hLine hPoints
  have hDLine : ContinuousOn (fun σ => D (σ,t)) (Set.Icc t s) :=
    hD.comp hLine hPoints
  have hI1 : IntervalIntegrable (fun σ => V (σ,t)*D (σ,t)) volume t s :=
    (hVLine.mul hDLine).intervalIntegrable_of_Icc hts
  have hI2 : IntervalIntegrable (fun σ => V (σ,t)*(a σ-a s)*We (σ,t)) volume t s :=
    ((hVLine.mul (hALine.sub continuousOn_const)).mul hWeLine).intervalIntegrable_of_Icc hts
  have hI3 : IntervalIntegrable (fun σ => V (σ,t)*Re (σ,t)) volume t s :=
    (hVLine.mul hReLine).intervalIntegrable_of_Icc hts
  have hSplit :
      (∫ σ in t..s, V (σ,t)*(D (σ,t)+(a σ-a s)*We (σ,t)+Re (σ,t))) =
        ((∫ σ in t..s, V (σ,t)*D (σ,t))+
         (∫ σ in t..s, V (σ,t)*(a σ-a s)*We (σ,t)))+
         (∫ σ in t..s, V (σ,t)*Re (σ,t)) := by
    calc
      _ = ∫ σ in t..s, (V (σ,t)*D (σ,t)+V (σ,t)*(a σ-a s)*We (σ,t))+
          V (σ,t)*Re (σ,t) := by
        apply intervalIntegral.integral_congr
        intro σ _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hI1.add hI2) hI3,
          intervalIntegral.integral_add hI1 hI2]
  have hIdentity := source_smallMassVolterraRegion_incoming_error_identity
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  change radiusCylinderChartShiftedScalarT F C c s t -
      radiusCylinderChartRadialBoundary F C c t +
      a s*(∫ σ in t..s, V (σ,t)*We (σ,t)) =
    -∫ σ in t..s, V (σ,t)*(D (σ,t)+(a σ-a s)*We (σ,t)+Re (σ,t)) at hIdentity
  have hPrimitive := source_smallMassVolterraRegion_incoming_primitive_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hCharge := source_smallMassVolterraRegion_incoming_charge_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hRemainder := source_smallMassVolterraRegion_incoming_remainder_absorbed
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  change |∫ σ in t..s, V (σ,t)*D (σ,t)| ≤ (16/3:ℝ)*M*H*r^(-(3:ℝ)/2) at hPrimitive
  change |∫ σ in t..s, V (σ,t)*(a σ-a s)*We (σ,t)| ≤
    (32/3:ℝ)*Real.sqrt 2*M*J*r^(-(3:ℝ)/2) at hCharge
  change |∫ σ in t..s, V (σ,t)*Re (σ,t)| ≤ (1/5:ℝ)*M*B*r^(-(3:ℝ)/2) at hRemainder
  rw [hIdentity,abs_neg,hSplit]
  calc
    _ ≤ (|∫ σ in t..s, V (σ,t)*D (σ,t)|+
      |∫ σ in t..s, V (σ,t)*(a σ-a s)*We (σ,t)|)+
      |∫ σ in t..s, V (σ,t)*Re (σ,t)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ((16/3:ℝ)*M*H*r^(-(3:ℝ)/2)+(32/3:ℝ)*Real.sqrt 2*M*J*r^(-(3:ℝ)/2))+
        (1/5:ℝ)*M*B*r^(-(3:ℝ)/2) :=
      add_le_add (add_le_add hPrimitive hCharge) hRemainder
    _ = _ := by ring

end ExtensionPrinciple.Proofs
