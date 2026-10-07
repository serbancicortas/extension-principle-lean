import ExtensionPrinciple.Proofs.SmallMassVolterraRemainder
import ExtensionPrinciple.Proofs.SmallMassVolterraBoundaryContinuity
import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingWaveIntegral
import ExtensionPrinciple.Proofs.SmallMassVolterraRegularity
import ExtensionPrinciple.Proofs.SidewaysChartBoundary
import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation

/-! The exact incoming error identity from the original scalar equation and
the constructed decomposition, latest TeX 1320–1366. All terms are evaluated
on the certified small-mass region and all interval integrability is derived
from source regularity there. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_smallMassVolterraRegion_incoming_error_identity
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
    radiusCylinderChartShiftedScalarT F C c s t -
        radiusCylinderChartRadialBoundary F C c t +
        a s * (∫ σ in t..s, V (σ,t)*We (σ,t)) =
      -∫ σ in t..s, V (σ,t) *
        (D (σ,t)+(a σ-a s)*We (σ,t)+Re (σ,t)) := by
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
  change radiusCylinderChartShiftedScalarT F C c s t -
      radiusCylinderChartRadialBoundary F C c t +
      a s * (∫ σ in t..s, V (σ,t)*We (σ,t)) =
    -∫ σ in t..s, V (σ,t) *
      (D (σ,t)+(a σ-a s)*We (σ,t)+Re (σ,t))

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
  have hScalarLine : ContinuousOn (fun σ => V (σ,t)*ψ (σ,t)) (Set.Icc t s) :=
    hVLine.mul hPsiLine
  have hUnitLine : ContinuousOn (fun σ => V (σ,t)*We (σ,t)) (Set.Icc t s) :=
    hVLine.mul hWeLine
  let err : ℝ → ℝ := fun σ => D (σ,t)+(a σ-a s)*We (σ,t)+Re (σ,t)
  have hErrLine : ContinuousOn err (Set.Icc t s) := by
    dsimp [err]
    exact (hDLine.add ((hALine.sub continuousOn_const).mul hWeLine)).add hReLine
  have hErrorLine : ContinuousOn (fun σ => V (σ,t)*err σ) (Set.Icc t s) :=
    hVLine.mul hErrLine
  have hScalarInt : IntervalIntegrable (fun σ => V (σ,t)*ψ (σ,t)) volume t s :=
    hScalarLine.intervalIntegrable_of_Icc hts
  have hUnitInt : IntervalIntegrable (fun σ => V (σ,t)*We (σ,t)) volume t s :=
    hUnitLine.intervalIntegrable_of_Icc hts
  have hErrorInt : IntervalIntegrable (fun σ => V (σ,t)*err σ) volume t s :=
    hErrorLine.intervalIntegrable_of_Icc hts
  have hWeightedUnitInt : IntervalIntegrable
      (fun σ => a s*(V (σ,t)*We (σ,t))) volume t s :=
    (continuousOn_const.mul hUnitLine).intervalIntegrable_of_Icc hts
  have hDecomposition : ∀ σ ∈ Set.Icc t s,
      ψ (σ,t) = a σ*We (σ,t)+D (σ,t)+Re (σ,t) := by
    intro σ hσ
    have hq := hPoints σ hσ
    have hReValue : Re (σ,t) = Rem ⟨(σ,t),hq⟩ :=
      closedRegionContinuousExtension_apply_eq hClosed Rem (σ,t) hq
    have hRemValue : Rem ⟨(σ,t),hq⟩ =
        ψ (σ,t)-a σ*We (σ,t)-D (σ,t) := by
      simpa only [Rem,ψ,a,D,We] using
        smallMassVolterraRemainder_apply hSource hC hGeometry hκ hK c
          hMass hBudget hδ hObservation ⟨(σ,t),hq⟩
    rw [← hReValue] at hRemValue
    change radiusCylinderChartShiftedScalar F C c σ t =
      radiusCylinderBoundaryCoefficient F C c σ*We (σ,t) +
        (∫ ρ in radiusCylinderChartAxisTime F C σ..t,
          radiusCylinderChartRadialBoundary F C c ρ) + Re (σ,t)
    linarith
  have hPointwise : ∀ σ ∈ Set.Icc t s,
      V (σ,t)*ψ (σ,t) = V (σ,t)*err σ+a s*(V (σ,t)*We (σ,t)) := by
    intro σ hσ
    rw [hDecomposition σ hσ]
    dsimp [err]
    ring
  have hIntegralSplit :
      (∫ σ in t..s, V (σ,t)*ψ (σ,t)) =
        (∫ σ in t..s, V (σ,t)*err σ)+
          a s*(∫ σ in t..s, V (σ,t)*We (σ,t)) := by
    calc
      (∫ σ in t..s, V (σ,t)*ψ (σ,t)) =
          ∫ σ in t..s, (V (σ,t)*err σ+a s*(V (σ,t)*We (σ,t))) := by
        apply intervalIntegral.integral_congr
        intro σ hσ
        rw [Set.uIcc_of_le hts] at hσ
        exact hPointwise σ hσ
      _ = (∫ σ in t..s, V (σ,t)*err σ)+
            (∫ σ in t..s, a s*(V (σ,t)*We (σ,t))) :=
          intervalIntegral.integral_add hErrorInt hWeightedUnitInt
      _ = (∫ σ in t..s, V (σ,t)*err σ)+
            a s*(∫ σ in t..s, V (σ,t)*We (σ,t)) := by
          rw [intervalIntegral.integral_const_mul]
  have hScalarIntegral := source_smallMassVolterraRegion_T_integral
    hSource hC hK hb0 c hp
  have htNonneg : 0 ≤ t :=
    (mul_nonneg (zero_le_one.trans hK) hC.2.1.le).trans hp.2.1
  have htUpper : t ≤ radiusCylinderBoundaryTime F C C.a1 :=
    hChart.2.2.trans hChart.1.2
  have hBoundaryDiagonal := radiusCylinder_chart_sideways_boundary hSource hC c
    ⟨htNonneg,htUpper⟩
  have hScalarIdentity : radiusCylinderChartShiftedScalarT F C c s t =
      R t - ∫ σ in t..s, V (σ,t)*ψ (σ,t) := by
    rw [hBoundaryDiagonal.2.1] at hScalarIntegral
    simpa only [R,V,ψ] using hScalarIntegral
  change radiusCylinderChartShiftedScalarT F C c s t -
      radiusCylinderChartRadialBoundary F C c t +
      a s*(∫ σ in t..s, V (σ,t)*We (σ,t)) =
    -∫ σ in t..s, V (σ,t)*err σ
  rw [hScalarIdentity,hIntegralSplit]
  ring

end ExtensionPrinciple.Proofs
