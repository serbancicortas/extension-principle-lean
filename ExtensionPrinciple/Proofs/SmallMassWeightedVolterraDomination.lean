import ExtensionPrinciple.Proofs.ClosedRegionVolterraOrder
import ExtensionPrinciple.Proofs.ClosedRegionVolterraLinearity
import ExtensionPrinciple.Proofs.SmallMassWeightedVolterra
import ExtensionPrinciple.Proofs.SmallMassVolterraCompact
import ExtensionPrinciple.Proofs.SmallMassVolterraRegularity
import ExtensionPrinciple.Proofs.SmallMassWeakPotential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Domination of the actual source Volterra operator by its weighted kernel
bound, latest TeX1284–1305. The test-function norm condition is an ordinary
continuous-function premise; source consumers must derive it from the concrete
chart map. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The source Volterra operator is controlled by the weighted double
integral whenever its continuous test function has the stated pointwise
weighted bound on the actual compact source region. -/
theorem source_radiusCylinder_small_observation_weighted_volterra_domination
    {ui κ K δ s t q N : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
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
    (hq : q < 1) {f : Point → ℝ} (hN : 0 ≤ N)
    (hf : ContinuousOn f (smallMassVolterraRegion ui F C K
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0))))
    (hBound : ∀ p ∈ smallMassVolterraRegion ui F C K
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)),
        |f p| ≤ N*(radiusCylinderChartRadius F C p.1 p.2)^q) :
    |sidewaysVolterraOperator
      (fun p : Point => radiusCylinderChartWavePotential F C p.1 p.2)
      f s t| ≤
      N*(8*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)/((2-q)*(1-q))) *
        (radiusCylinderChartRadius F C s t)^(q-1) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  let V : Point → ℝ := fun p => radiusCylinderChartWavePotential F C p.1 p.2
  let P : Point → ℝ := fun p => (radiusCylinderChartRadius F C p.1 p.2)^q
  have hM : 0 < M := by
    dsimp [M]
    exact mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hChart := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
    hSource hC s t).mp hp.1
  have hts : t ≤ s := hChart.2.2
  have hPoints : ∀ σ ∈ Set.Icc t s, ∀ z ∈ Set.Icc t σ, (σ,z) ∈ S := by
    intro σ hσ z hz
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp hσ hz).1
  have hScompact : IsCompact S := smallMassVolterraRegion_isCompact hSource hC hK
  have hSclosed : IsClosed S := hScompact.isClosed
  rcases source_smallMassVolterraRegion_fields_continuousOn
      hSource hC hb0 c with
    ⟨_hInverseCont,_hOff,hRadiusCont,_hShiftedCont,
      hPotentialCont,_hOutgoingCont,_hIncomingCont⟩
  have hRadiusPos : ∀ p ∈ S,
      0 < radiusCylinderChartRadius F C p.1 p.2 := by
    intro p hpS
    exact lt_of_lt_of_le hb0 hpS.2.2
  have hPcontinuous : ContinuousOn P S := by
    exact hRadiusCont.rpow_const (fun p hpS => Or.inl (ne_of_gt (hRadiusPos p hpS)))
  have hVcontinuous : ContinuousOn V S := by
    exact hPotentialCont
  have hVnonneg : ∀ p ∈ S, 0 ≤ V p := by
    intro p hpS
    have hWeak := source_radiusCylinder_small_observation_weak_potential_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hpS
    exact hWeak.1
  have hMaxContinuous : ContinuousOn (fun p => N*P p) S :=
    continuousOn_const.mul hPcontinuous
  have hMinContinuous : ContinuousOn (fun p => -N*P p) S :=
    (continuousOn_const.mul hPcontinuous)
  have hUpperOrder : ∀ p ∈ S, f p ≤ N*P p := by
    intro p hpS
    have hAbs := abs_le.mp (hBound p hpS)
    simpa only [P] using hAbs.2
  have hLowerOrder : ∀ p ∈ S, -N*P p ≤ f p := by
    intro p hpS
    have hAbs := abs_le.mp (hBound p hpS)
    calc
      -N*P p = -(N*(radiusCylinderChartRadius F C p.1 p.2)^q) := by ring
      _ ≤ f p := by simpa only [P] using hAbs.1
  have hUpperOperator := closedRegion_sidewaysVolterraOperator_mono
    hSclosed hVcontinuous hf hMaxContinuous hts hPoints hVnonneg hUpperOrder
  have hLowerOperator := closedRegion_sidewaysVolterraOperator_mono
    hSclosed hVcontinuous hMinContinuous hf hts hPoints hVnonneg hLowerOrder
  have hPotentialBound := source_radiusCylinder_small_observation_weighted_volterra_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp hq
  have hUpperScale :
      sidewaysVolterraOperator V (fun p => N*P p) s t =
        N*sidewaysVolterraOperator V P s t :=
    sidewaysVolterraOperator_const_mul N s t
  have hLowerScale :
      sidewaysVolterraOperator V (fun p => -N*P p) s t =
        (-N)*sidewaysVolterraOperator V P s t :=
    sidewaysVolterraOperator_const_mul (-N) s t
  have hLower :
      -(N*sidewaysVolterraOperator V P s t) ≤
        sidewaysVolterraOperator V f s t := by
    calc
      -(N*sidewaysVolterraOperator V P s t) =
          (-N)*sidewaysVolterraOperator V P s t := by ring
      _ = sidewaysVolterraOperator V (fun p => -N*P p) s t := hLowerScale.symm
      _ ≤ sidewaysVolterraOperator V f s t := hLowerOperator
  have hUpper :
      sidewaysVolterraOperator V f s t ≤
        N*sidewaysVolterraOperator V P s t := by
    calc
      sidewaysVolterraOperator V f s t ≤
          sidewaysVolterraOperator V (fun p => N*P p) s t := hUpperOperator
      _ = N*sidewaysVolterraOperator V P s t := hUpperScale
  have hBoundAbs :
      |sidewaysVolterraOperator V f s t| ≤
        N*sidewaysVolterraOperator V P s t := abs_le.mpr ⟨hLower,hUpper⟩
  calc
    |sidewaysVolterraOperator V f s t| ≤
        N*sidewaysVolterraOperator V P s t := hBoundAbs
    _ ≤ N*(8*M/((2-q)*(1-q))) *
        (radiusCylinderChartRadius F C s t)^(q-1) := by
      dsimp [V,P]
      have hScaled := mul_le_mul_of_nonneg_left hPotentialBound hN
      calc
        N*sidewaysVolterraOperator
            (fun p : Point => radiusCylinderChartWavePotential F C p.1 p.2)
            (fun p : Point => (radiusCylinderChartRadius F C p.1 p.2)^q) s t ≤
            N*((8*M/((2-q)*(1-q))) *
              (radiusCylinderChartRadius F C s t)^(q-1)) := hScaled
        _ = N*(8*M/((2-q)*(1-q))) *
            (radiusCylinderChartRadius F C s t)^(q-1) := by ring

end ExtensionPrinciple.Proofs
