import ExtensionPrinciple.Proofs.SmallMassVolterraRadialIntegral
import ExtensionPrinciple.Proofs.SmallMassVolterraCompact
import ExtensionPrinciple.Proofs.WeightedVolterraAgeComparison
import ExtensionPrinciple.Proofs.SmallMassWeakRadiusGrowth
import ExtensionPrinciple.Proofs.ClosedRegionInnerContinuity

/-! The two-level weighted Volterra estimate, latest TeX1278–1288.
The inner radial estimate and affine radius growth are source-derived; the
outer comparison uses the finite age-coordinate power integral. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The actual source wave potential has the weighted double-integral bound
on the entered small-mass chart region. -/
theorem source_radiusCylinder_small_observation_weighted_volterra_bound
    {ui κ K δ s t q : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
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
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)))
    (hq : q < 1) :
    (∫ σ in t..s, ∫ z in t..σ,
      radiusCylinderChartWavePotential F C σ z *
        (radiusCylinderChartRadius F C σ z)^q) ≤
      (8*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)/((2-q)*(1-q))) *
        (radiusCylinderChartRadius F C s t)^(q-1) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  let I := Set.Icc t s
  let H : Point → ℝ := fun p => radiusCylinderChartWavePotential F C p.1 p.2 *
    (radiusCylinderChartRadius F C p.1 p.2)^q
  let R : ℝ → ℝ := fun σ => radiusCylinderChartRadius F C σ t
  let J : ℝ → ℝ := fun σ => ∫ z in t..σ, H (σ,z)
  have hM : 0 < M := by
    dsimp [M]
    exact mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hChart := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
    hSource hC s t).mp hp.1
  have hts : t ≤ s := hChart.2.2
  have hTriRegion : ∀ σ ∈ I, ∀ z ∈ Set.Icc t σ, (σ,z) ∈ S := by
    intro σ hσ z hz
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp hσ hz).1
  have hScompact : IsCompact S := smallMassVolterraRegion_isCompact hSource hC hK
  have hSclosed : IsClosed S := hScompact.isClosed
  rcases source_smallMassVolterraRegion_fields_continuousOn
      hSource hC hb0 c with
    ⟨_hInverseCont,_hOff,hRadiusRegion,_hShiftedRegion,
      hPotentialRegion,_hOutgoingRegion,_hIncomingRegion⟩
  have hRadiusPositive : ∀ p ∈ S,
      0 < radiusCylinderChartRadius F C p.1 p.2 := by
    intro p hpS
    exact lt_of_lt_of_le hb0 hpS.2.2
  have hRadiusRpow : ContinuousOn
      (fun p : Point => (radiusCylinderChartRadius F C p.1 p.2)^q) S :=
    hRadiusRegion.rpow_const (fun p hpS =>
      Or.inl (ne_of_gt (hRadiusPositive p hpS)))
  have hHcontinuous : ContinuousOn H S := by
    exact hPotentialRegion.mul hRadiusRpow
  have hHpoints : ∀ σ ∈ I, ∀ z ∈ Set.Icc t σ, (σ,z) ∈ S := hTriRegion
  have hJcontinuous : ContinuousOn J I := by
    exact closedRegion_inner_integral_continuousOn hSclosed hHcontinuous hts hHpoints
  have hJintegrable : IntervalIntegrable J volume t s :=
    hJcontinuous.intervalIntegrable_of_Icc hts
  have hOuterCurve : ContinuousOn (fun σ : ℝ => (σ,t)) I :=
    continuousOn_id.prodMk continuousOn_const
  have hOuterMaps : Set.MapsTo (fun σ : ℝ => (σ,t)) I S := by
    intro σ hσ
    exact hTriRegion σ hσ t ⟨le_rfl,hσ.1⟩
  have hRcontinuous : ContinuousOn R I := by
    change ContinuousOn (fun σ : ℝ =>
      radiusCylinderChartRadius F C (σ,t).1 (σ,t).2) I
    exact hRadiusRegion.comp hOuterCurve hOuterMaps
  have hr0 : 0 < radiusCylinderChartRadius F C s t :=
    lt_of_lt_of_le hb0 hp.2.2
  have hGrowth : ∀ σ ∈ I,
      radiusCylinderChartRadius F C s t + (s-σ)/2 ≤ R σ := by
    intro σ hσ
    exact source_radiusCylinder_small_observation_weak_radius_growth
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp hσ
  have hRpositive : ∀ σ ∈ I, 0 < R σ := by
    intro σ hσ
    exact lt_of_lt_of_le hr0 (by
      have h := hGrowth σ hσ
      linarith only [h, hσ.2])
  have hRpowContinuous : ContinuousOn (fun σ => R σ^(q-2)) I :=
    hRcontinuous.rpow_const (fun σ hσ => Or.inl (ne_of_gt (hRpositive σ hσ)))
  have hDen2 : 0 < 2-q := by linarith
  have hDen1 : 0 < 1-q := by linarith
  have hScaledRpowContinuous : ContinuousOn
      (fun σ => (4*M/(2-q))*R σ^(q-2)) I :=
    continuousOn_const.mul hRpowContinuous
  have hScaledRpowIntegrable :
      IntervalIntegrable (fun σ => (4*M/(2-q))*R σ^(q-2)) volume t s :=
    hScaledRpowContinuous.intervalIntegrable_of_Icc hts
  have hInnerBound : ∀ σ ∈ I,
      J σ ≤ (4*M/(2-q))*R σ^(q-2) := by
    intro σ hσ
    have hq2 : q < 2 := by linarith
    have hRadial := source_radiusCylinder_small_observation_radial_volterra_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp hσ hq2
    exact hRadial
  have hOuterComparison := intervalIntegral.integral_mono_on hts
    hJintegrable hScaledRpowIntegrable (fun σ hσ => hInnerBound σ hσ)
  have hAge := weightedVolterra_radius_age_comparison hts hr0 hq hRcontinuous hGrowth
  have hCoef : 0 ≤ 4*M/(2-q) :=
    div_nonneg (by positivity) hDen2.le
  calc
    (∫ σ in t..s, ∫ z in t..σ,
        radiusCylinderChartWavePotential F C σ z *
          (radiusCylinderChartRadius F C σ z)^q)
      = ∫ σ in t..s, J σ := by
          apply intervalIntegral.integral_congr
          intro σ hσ
          rfl
    _ ≤ ∫ σ in t..s, (4*M/(2-q))*R σ^(q-2) := hOuterComparison
    _ = (4*M/(2-q)) * (∫ σ in t..s, R σ^(q-2)) := by
          exact intervalIntegral.integral_const_mul _ _
    _ ≤ (4*M/(2-q)) * (2*(radiusCylinderChartRadius F C s t)^(q-1)/(1-q)) :=
          mul_le_mul_of_nonneg_left hAge hCoef
    _ = (8*M/((2-q)*(1-q))) *
        (radiusCylinderChartRadius F C s t)^(q-1) := by
          field_simp [ne_of_gt hDen2, ne_of_gt hDen1]
          ring

end ExtensionPrinciple.Proofs
