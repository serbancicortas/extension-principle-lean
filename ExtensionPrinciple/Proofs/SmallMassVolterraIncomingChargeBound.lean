import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingAgeMoment
import ExtensionPrinciple.Proofs.SmallObservationChargeIncrement
import ExtensionPrinciple.Proofs.SmallMassVolterraUnitResolvent
import ExtensionPrinciple.Proofs.SmallMassVolterraBoundaryContinuity
import ExtensionPrinciple.Proofs.SmallMassVolterraInvariance
import ExtensionPrinciple.Proofs.SmallMassWeakPotential
import ExtensionPrinciple.Proofs.ClosedRegionContinuousExtension

/-! The actual incoming charge-error integral, latest TeX 1352–1366.
The charge increment is used only on the certified source time interval,
and the unit-resolvent extension is evaluated only at actual region points. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_smallMassVolterraRegion_incoming_charge_bound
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
    |∫ σ in t..s,
        radiusCylinderChartWavePotential F C σ t *
          (radiusCylinderBoundaryCoefficient F C c σ -
            radiusCylinderBoundaryCoefficient F C c s) *
          closedRegionContinuousExtension
            (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
            (smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
              hMass hBudget hδ hObservation) (σ,t)| ≤
      ((32:ℝ)/3)*Real.sqrt 2*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)*
        Real.sqrt (3*(1+K)*Internal.boundaryObservation F C c C.a0 C.a1)*
          (radiusCylinderChartRadius F C s t)^(-(3:ℝ)/2) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  let I := Set.Icc t s
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let A := 3*(1+K)*E
  let N := 2*Real.sqrt A
  let W : C(S,ℝ) := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let We := closedRegionContinuousExtension hClosed W
  let V : Point → ℝ := fun q => radiusCylinderChartWavePotential F C q.1 q.2
  let a : ℝ → ℝ := radiusCylinderBoundaryCoefficient F C c
  let f : ℝ → ℝ := fun σ => (a σ-a s)*We (σ,t)
  have hM : 0 < M := by dsimp [M]; positivity
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hChart :=
    (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hp.1
  have hts : t ≤ s := hChart.2.2
  have hMaps : Set.MapsTo (fun σ : ℝ => (σ,t)) I S := by
    intro σ hσ
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp
      hσ ⟨le_rfl,hσ.1⟩).1
  have hPoints : ∀ σ ∈ I, (σ,t) ∈ S := fun σ hσ => hMaps hσ
  have hFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) hSource hC hb0 c
  have hVregion : ContinuousOn V S := by
    simpa only [V] using hFields.2.2.2.2.1
  have hVraw := hVregion.comp (continuousOn_id.prodMk continuousOn_const) hMaps
  have hVcont : ContinuousOn (fun σ : ℝ => V (σ,t)) I := by
    simpa only [Function.comp_def, id_def] using hVraw
  have hVnonneg : ∀ σ ∈ I, 0 ≤ V (σ,t) := by
    intro σ hσ
    exact (source_radiusCylinder_small_observation_weak_potential_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation (hMaps hσ)).1
  have hBoundary := source_smallMassVolterraRegion_charge_and_radialPrimitive_continuousOn
    hSource hC hGeometry hK hb0 c
  have hAregion : ContinuousOn (fun q : Point => a q.1) S := by
    simpa only [a] using hBoundary.1
  have hWeRegion : ContinuousOn We S := We.continuous.continuousOn
  let line : ℝ → Point := fun σ => (σ,t)
  have hLine : ContinuousOn line I := continuousOn_id.prodMk continuousOn_const
  have hAraw := hAregion.comp hLine hPoints
  have hAline : ContinuousOn a I := by
    simpa only [Function.comp_def] using hAraw
  have hWeraw := hWeRegion.comp hLine hPoints
  have hWeline : ContinuousOn (fun σ : ℝ => We (σ,t)) I := by
    simpa only [Function.comp_def] using hWeraw
  have hfcont : ContinuousOn f I := by
    dsimp [f]
    exact (hAline.sub continuousOn_const).mul hWeline
  have hAgeCont : ContinuousOn (fun σ : ℝ => Real.sqrt (s-σ)) I :=
    (continuousOn_const.sub continuousOn_id).sqrt
  have hChartTime : s ∈ Set.Icc (K*C.radius)
      (radiusCylinderBoundaryTime F C C.a1) :=
    ⟨hp.2.1.trans hChart.2.2,hChart.1.2⟩
  have hObservationNonneg : 0 ≤ E := by
    change 0 ≤ Internal.boundaryObservation F C c C.a0 C.a1
    rw [← radiusCylinder_boundaryObservation_chart hSource hC c]
    apply intervalIntegral.integral_nonneg
      (radiusCylinder_coordinate_inverse_properties hSource hC).1.1.le
    intro σ _
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hANonneg : 0 ≤ A := by dsimp [A]; positivity
  have hNnonneg : 0 ≤ N := by dsimp [N]; positivity
  have hSqrtSplit : ∀ σ ∈ I,
      Real.sqrt (3*(1+K)*(s-σ)*E) = Real.sqrt A*Real.sqrt (s-σ) := by
    intro σ hσ
    have hAge : 0 ≤ s-σ := sub_nonneg.mpr hσ.2
    calc
      Real.sqrt (3*(1+K)*(s-σ)*E) = Real.sqrt (A*(s-σ)) := by
        congr 1
        dsimp [A]
        ring
      _ = Real.sqrt A*Real.sqrt (s-σ) := by
        exact Real.sqrt_mul hANonneg (s-σ)
  have hLateS : s ∈ Set.Icc (K*C.radius)
      (radiusCylinderBoundaryTime F C C.a1) := hChartTime
  have hPoint : ∀ σ ∈ I, |f σ| ≤ N*Real.sqrt (s-σ) := by
    intro σ hσ
    have hLateSigma : σ ∈ Set.Icc (K*C.radius)
        (radiusCylinderBoundaryTime F C C.a1) :=
      ⟨hp.2.1.trans hσ.1,hσ.2.trans hLateS.2⟩
    have hIncrement := source_radiusCylinder_boundaryCoefficient_increment
      hSource hC hGeometry hK c hBudget hLateSigma hLateS hσ.2
    rw [hSqrtSplit σ hσ] at hIncrement
    have hWeBounds : 1 ≤ We (σ,t) ∧ We (σ,t) ≤ 2 := by
      have hSpec := smallMassVolterraUnitResolvent_spec
        hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
      change W = ContinuousMap.const _ 1 +
          smallMassWeightedVolterraContinuousMap hSource hC hK hb0 0 W ∧
        (∀ p, 1 ≤ W p ∧ W p ≤ 2) ∧
        (∀ W' : C(S,ℝ), W' = ContinuousMap.const _ 1 +
          smallMassWeightedVolterraContinuousMap hSource hC hK hb0 0 W' → W' = W)
        at hSpec
      have hExt := closedRegionContinuousExtension_apply_eq hClosed W (σ,t) (hPoints σ hσ)
      rw [hExt]
      exact hSpec.2.1 ⟨(σ,t),hPoints σ hσ⟩
    have hWeNonneg : 0 ≤ We (σ,t) := zero_le_one.trans hWeBounds.1
    calc
      abs (f σ) = abs ((a σ-a s)*We (σ,t)) := rfl
      _ = abs (a σ-a s)*We (σ,t) := by rw [abs_mul,abs_of_nonneg hWeNonneg]
      _ ≤ (Real.sqrt A*Real.sqrt (s-σ))*We (σ,t) :=
        mul_le_mul_of_nonneg_right hIncrement hWeNonneg
      _ ≤ (Real.sqrt A*Real.sqrt (s-σ))*2 :=
        mul_le_mul_of_nonneg_left hWeBounds.2
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = N*Real.sqrt (s-σ) := by dsimp [N]; ring
  have hComparison := closedInterval_positiveKernel_abs_integral_bound
    hts hVcont hfcont hAgeCont hVnonneg hPoint
  have hAgeMoment := source_radiusCylinder_small_observation_incoming_age_moment_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hIntegralEq :
      (∫ σ in t..s,
        radiusCylinderChartWavePotential F C σ t *
          (radiusCylinderBoundaryCoefficient F C c σ -
            radiusCylinderBoundaryCoefficient F C c s) *
          closedRegionContinuousExtension hClosed W (σ,t)) =
        (∫ σ in t..s, V (σ,t)*f σ) := by
    apply intervalIntegral.integral_congr
    intro σ _
    change (radiusCylinderChartWavePotential F C σ t *
        (radiusCylinderBoundaryCoefficient F C c σ -
          radiusCylinderBoundaryCoefficient F C c s)) *
        closedRegionContinuousExtension hClosed W (σ,t) =
      radiusCylinderChartWavePotential F C σ t *
        ((radiusCylinderBoundaryCoefficient F C c σ -
          radiusCylinderBoundaryCoefficient F C c s) *
          closedRegionContinuousExtension hClosed W (σ,t))
    ring
  calc
    abs (∫ σ in t..s,
        radiusCylinderChartWavePotential F C σ t *
          (radiusCylinderBoundaryCoefficient F C c σ -
            radiusCylinderBoundaryCoefficient F C c s) *
          closedRegionContinuousExtension hClosed W (σ,t)) =
        abs (∫ σ in t..s, V (σ,t)*f σ) := congrArg abs hIntegralEq
    _ ≤
        N*(∫ σ in t..s, V (σ,t)*Real.sqrt (s-σ)) := hComparison
    _ ≤ N*(((16:ℝ)/3)*Real.sqrt 2*M*
        (radiusCylinderChartRadius F C s t)^(-(3:ℝ)/2)) :=
      mul_le_mul_of_nonneg_left hAgeMoment hNnonneg
    _ = ((32:ℝ)/3)*Real.sqrt 2*M*Real.sqrt A*
        (radiusCylinderChartRadius F C s t)^(-(3:ℝ)/2) := by
      dsimp [N,A,M]
      ring

end ExtensionPrinciple.Proofs
