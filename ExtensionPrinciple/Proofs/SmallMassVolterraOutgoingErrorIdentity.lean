import ExtensionPrinciple.Proofs.SmallMassVolterraRemainder
import ExtensionPrinciple.Proofs.SmallMassVolterraBoundaryContinuity
import ExtensionPrinciple.Proofs.SmallMassVolterraWaveIntegral
import ExtensionPrinciple.Proofs.SmallMassVolterraRegularity

/-! The exact outgoing error identity from the source scalar equation and
the constructed decomposition, latest TeX 1320–1348 and 1368–1373. All
integrals use only the certified actual small-mass region. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_smallMassVolterraRegion_outgoing_error_identity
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
    radiusCylinderChartShiftedScalarS F C c s t -
        radiusCylinderChartShiftedScalarS F C c s s =
      a s*(∫ z in t..s, V (s,z)*We (s,z)) +
        (∫ z in t..s, V (s,z)*D (s,z)) +
        (∫ z in t..s, V (s,z)*Re (s,z)) := by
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
  change radiusCylinderChartShiftedScalarS F C c s t -
      radiusCylinderChartShiftedScalarS F C c s s =
    a s*(∫ z in t..s, V (s,z)*We (s,z)) +
      (∫ z in t..s, V (s,z)*D (s,z)) +
      (∫ z in t..s, V (s,z)*Re (s,z))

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
  have hD : ContinuousOn D S := by
    simpa only [D] using hBoundary.2
  have hWe : ContinuousOn We S := We.continuous.continuousOn
  have hRe : ContinuousOn Re S := Re.continuous.continuousOn
  have hChart :=
    (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hp.1
  have hts : t ≤ s := hChart.2.2
  have hPoints : ∀ z ∈ Set.Icc t s, (s,z) ∈ S := by
    intro z hz
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp
      ⟨hts,le_rfl⟩ hz).1
  let line : ℝ → Point := fun z => (s,z)
  have hLine : ContinuousOn line (Set.Icc t s) := continuousOn_const.prodMk continuousOn_id
  have hVLine : ContinuousOn (fun z => V (s,z)) (Set.Icc t s) :=
    hV.comp hLine hPoints
  have hPsiLine : ContinuousOn (fun z => ψ (s,z)) (Set.Icc t s) :=
    hPsi.comp hLine hPoints
  have hWeLine : ContinuousOn (fun z => We (s,z)) (Set.Icc t s) :=
    hWe.comp hLine hPoints
  have hReLine : ContinuousOn (fun z => Re (s,z)) (Set.Icc t s) :=
    hRe.comp hLine hPoints
  have hDLine : ContinuousOn (fun z => D (s,z)) (Set.Icc t s) :=
    hD.comp hLine hPoints
  have hScalarLine : ContinuousOn (fun z => V (s,z)*ψ (s,z)) (Set.Icc t s) :=
    hVLine.mul hPsiLine
  have hUnitLine : ContinuousOn (fun z => V (s,z)*We (s,z)) (Set.Icc t s) :=
    hVLine.mul hWeLine
  have hDProductLine : ContinuousOn (fun z => V (s,z)*D (s,z)) (Set.Icc t s) :=
    hVLine.mul hDLine
  have hReProductLine : ContinuousOn (fun z => V (s,z)*Re (s,z)) (Set.Icc t s) :=
    hVLine.mul hReLine
  have hScalarInt : IntervalIntegrable (fun z => V (s,z)*ψ (s,z)) volume t s :=
    hScalarLine.intervalIntegrable_of_Icc hts
  have hUnitInt : IntervalIntegrable (fun z => V (s,z)*We (s,z)) volume t s :=
    hUnitLine.intervalIntegrable_of_Icc hts
  have hDInt : IntervalIntegrable (fun z => V (s,z)*D (s,z)) volume t s :=
    hDProductLine.intervalIntegrable_of_Icc hts
  have hReInt : IntervalIntegrable (fun z => V (s,z)*Re (s,z)) volume t s :=
    hReProductLine.intervalIntegrable_of_Icc hts
  have hWeightedUnitInt : IntervalIntegrable
      (fun z => a s*(V (s,z)*We (s,z))) volume t s :=
    (continuousOn_const.mul hUnitLine).intervalIntegrable_of_Icc hts
  have hDecomposition : ∀ z ∈ Set.Icc t s,
      ψ (s,z) = a s*We (s,z)+D (s,z)+Re (s,z) := by
    intro z hz
    have hq := hPoints z hz
    have hReValue : Re (s,z) = Rem ⟨(s,z),hq⟩ :=
      closedRegionContinuousExtension_apply_eq hClosed Rem (s,z) hq
    have hRemValue : Rem ⟨(s,z),hq⟩ =
        ψ (s,z)-a s*We (s,z)-D (s,z) := by
      simpa only [Rem,ψ,a,D,We] using
        smallMassVolterraRemainder_apply hSource hC hGeometry hκ hK c
          hMass hBudget hδ hObservation ⟨(s,z),hq⟩
    rw [← hReValue] at hRemValue
    change radiusCylinderChartShiftedScalar F C c s z =
      radiusCylinderBoundaryCoefficient F C c s*We (s,z) +
        (∫ ρ in radiusCylinderChartAxisTime F C s..z,
          radiusCylinderChartRadialBoundary F C c ρ) + Re (s,z)
    linarith
  have hPointwise : ∀ z ∈ Set.Icc t s,
      V (s,z)*ψ (s,z) =
        a s*(V (s,z)*We (s,z)) + V (s,z)*D (s,z) + V (s,z)*Re (s,z) := by
    intro z hz
    rw [hDecomposition z hz]
    ring
  have hIntegralSplit :
      (∫ z in t..s, V (s,z)*ψ (s,z)) =
        a s*(∫ z in t..s, V (s,z)*We (s,z)) +
          (∫ z in t..s, V (s,z)*D (s,z)) +
          (∫ z in t..s, V (s,z)*Re (s,z)) := by
    calc
      (∫ z in t..s, V (s,z)*ψ (s,z)) =
          ∫ z in t..s,
            (a s*(V (s,z)*We (s,z)) + V (s,z)*D (s,z) + V (s,z)*Re (s,z)) := by
        apply intervalIntegral.integral_congr
        intro z hz
        rw [Set.uIcc_of_le hts] at hz
        exact hPointwise z hz
      _ = (∫ z in t..s, a s*(V (s,z)*We (s,z))) +
            (∫ z in t..s, V (s,z)*D (s,z)) +
            (∫ z in t..s, V (s,z)*Re (s,z)) := by
          rw [intervalIntegral.integral_add (hWeightedUnitInt.add hDInt) hReInt,
            intervalIntegral.integral_add hWeightedUnitInt hDInt]
      _ = a s*(∫ z in t..s, V (s,z)*We (s,z)) +
            (∫ z in t..s, V (s,z)*D (s,z)) +
            (∫ z in t..s, V (s,z)*Re (s,z)) := by
          rw [intervalIntegral.integral_const_mul]
  have hScalarIntegral := source_smallMassVolterraRegion_S_integral
    hSource hC hK hb0 c hp
  change radiusCylinderChartShiftedScalarS F C c s t -
      radiusCylinderChartShiftedScalarS F C c s s =
      a s*(∫ z in t..s, V (s,z)*We (s,z)) +
        (∫ z in t..s, V (s,z)*D (s,z)) +
        (∫ z in t..s, V (s,z)*Re (s,z))
  rw [hIntegralSplit] at hScalarIntegral
  linarith

end ExtensionPrinciple.Proofs
