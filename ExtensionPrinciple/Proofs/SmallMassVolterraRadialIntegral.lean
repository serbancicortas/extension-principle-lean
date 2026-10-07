import ExtensionPrinciple.Proofs.SmallMassWeakPotential
import ExtensionPrinciple.Proofs.SmallMassVolterraRegularity
import ExtensionPrinciple.Proofs.SmallMassVolterraInvariance
import ExtensionPrinciple.Proofs.CylinderChartRadiusTransport
import ExtensionPrinciple.Proofs.WeightedRadiusPrimitive
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The source-derived radial Volterra estimate, latest TeX1273–1283.
All chart regularity, slice derivatives, and integrability are produced from
the actual source region; the only integration data are the displayed source
smallness hypotheses. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Integrating the source wave potential along an actual incoming chart
segment gives the radial Volterra kernel bound. -/
theorem source_radiusCylinder_small_observation_radial_volterra_bound
    {ui κ K δ s t σ q : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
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
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)) )
    (hσ : σ ∈ Set.Icc t s) (hq : q < 2) :
    (∫ z in t..σ, radiusCylinderChartWavePotential F C σ z *
      (radiusCylinderChartRadius F C σ z)^q) ≤
      (4*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)/(2-q)) *
        (radiusCylinderChartRadius F C σ t)^(q-2) := by
  let I := Set.Icc t σ
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let R := fun z => radiusCylinderChartRadius F C σ z
  let B := fun z => radiusCylinderIncomingRate F C
    (radiusCylinderOutgoingTimeInverse F C σ)
    (radiusCylinderIncomingTimeInverse F C z)
  let V := fun z => radiusCylinderChartWavePotential F C σ z
  let f := fun z => V z * R z ^ q
  let g := fun z => (4*M)*(B z * R z^(q-3))
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hRegion : ∀ z ∈ I,
      (σ,z) ∈ smallMassVolterraRegion ui F C K b0 := by
    intro z hz
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp hσ hz).1
  rcases source_smallMassVolterraRegion_fields_continuousOn
      hSource hC hb0 c with
    ⟨_hInverseCont,_hOff,_hRadiusOnRegion,_hShiftedOnRegion,
      hPotentialOnRegion,_hOutgoingOnRegion,hIncomingOnRegion⟩
  have hCurve : ContinuousOn (fun z : ℝ => (σ,z)) I :=
    continuousOn_const.prodMk continuousOn_id
  have hCurveMaps : Set.MapsTo (fun z : ℝ => (σ,z)) I
      (smallMassVolterraRegion ui F C K b0) := by
    intro z hz
    exact hRegion z hz
  have hPotentialCont : ContinuousOn V I := by
    change ContinuousOn (fun z : ℝ =>
      radiusCylinderChartWavePotential F C (σ,z).1 (σ,z).2) I
    exact hPotentialOnRegion.comp hCurve hCurveMaps
  have hRateCont : ContinuousOn B I := by
    change ContinuousOn (fun z : ℝ =>
      radiusCylinderIncomingRate F C
        (radiusCylinderOutgoingTimeInverse F C (σ,z).1)
        (radiusCylinderIncomingTimeInverse F C (σ,z).2)) I
    exact hIncomingOnRegion.comp hCurve hCurveMaps
  have hRadiusCont : ContinuousOn R I := by
    change ContinuousOn (fun z : ℝ =>
      radiusCylinderChartRadius F C (σ,z).1 (σ,z).2) I
    exact _hRadiusOnRegion.comp hCurve hCurveMaps
  have hRegionRadius : ∀ z ∈ I, b0 ≤ R z := by
    intro z hz
    exact (hRegion z hz).2.2
  have hRadiusPos : ∀ z ∈ I, 0 < R z := by
    intro z hz
    exact lt_of_lt_of_le hb0 (hRegionRadius z hz)
  have hSliceSubset : I ⊆ radiusCylinderChartTSlice
      (originalTriangle ui) F C σ := by
    intro z hz
    change (σ,z) ∈ radiusCylinderChartPoints (originalTriangle ui) F C
    exact ((hRegion z hz).1)
  have hRadiusDerivative : ∀ z ∈ I,
      HasDerivWithinAt R (B z) I z := by
    intro z hz
    have hChart := (hRegion z hz).1
    have hPartial := (radiusCylinder_chartRadius_partialDerivatives
      hSource hC σ z hChart).2
    have hWithin := hPartial.mono hSliceSubset
    change HasDerivWithinAt R (B z) I z
    convert hWithin using 1 <;> rfl
  have hRpowCont : ContinuousOn (fun z => R z ^ (q-3)) I :=
    hRadiusCont.rpow_const (fun z hz => Or.inl (ne_of_gt (hRadiusPos z hz)))
  have hFCont : ContinuousOn f I := by
    exact hPotentialCont.mul (hRadiusCont.rpow_const
      (fun z hz => Or.inl (ne_of_gt (hRadiusPos z hz))))
  have hGCont : ContinuousOn g I := by
    exact continuousOn_const.mul (hRateCont.mul hRpowCont)
  have hPointwise : ∀ z ∈ I, f z ≤ g z := by
    intro z hz
    have hRegionPoint := hRegion z hz
    have hWeak := source_radiusCylinder_small_observation_weak_potential_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hRegionPoint
    have hPowNonneg : 0 ≤ R z ^ q := Real.rpow_nonneg (hRadiusPos z hz).le q
    have hPoint : V z * R z ^ q ≤
        (4*M*B z/(R z)^3)*R z ^ q := by
      dsimp [V,B,R]
      exact mul_le_mul_of_nonneg_right hWeak.2 hPowNonneg
    have hPowerIdentity : (R z)^q/(R z)^3 = (R z)^(q-3) := by
      have hThree : (R z)^(3:ℝ) = (R z)^(3:ℕ) := Real.rpow_natCast (R z) 3
      calc
        (R z)^q/(R z)^(3:ℕ) = (R z)^q/(R z)^(3:ℝ) :=
          congrArg (fun d : ℝ => (R z)^q/d) hThree.symm
        _ = (R z)^(q-3) := (Real.rpow_sub (hRadiusPos z hz) q 3).symm
    dsimp [f,g]
    calc
      V z * R z ^ q ≤ (4*M*B z/(R z)^3)*R z ^ q := hPoint
      _ = (4*M*B z)*((R z)^q/(R z)^3) := by ring
      _ = (4*M)*(B z*(R z)^(q-3)) := by rw [hPowerIdentity]; ring
  have hFint : IntervalIntegrable f volume t σ :=
    hFCont.intervalIntegrable_of_Icc hσ.1
  have hGint : IntervalIntegrable g volume t σ :=
    hGCont.intervalIntegrable_of_Icc hσ.1
  have hComparison := intervalIntegral.integral_mono_on hσ.1 hFint hGint hPointwise
  have hDerivative := hRadiusDerivative
  have hPrimitive := intervalIntegral_weighted_radius_rpow hσ.1
    hRadiusCont hRateCont hRadiusPos hDerivative hq
  have hEnd : σ ∈ I := ⟨hσ.1,le_rfl⟩
  have hPrimitiveBound :
      (∫ z in t..σ, B z * R z^(q-3)) ≤ R t^(q-2)/(2-q) := by
    rw [hPrimitive]
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr hq).le
    exact sub_le_self _ (Real.rpow_nonneg (hRadiusPos σ hEnd).le _)
  calc
    (∫ z in t..σ, V z * R z^q) ≤ ∫ z in t..σ, g z := hComparison
    _ = (4*M)*(∫ z in t..σ, B z * R z^(q-3)) := by
      dsimp [g]
      exact intervalIntegral.integral_const_mul _ _
    _ ≤ (4*M)*(R t^(q-2)/(2-q)) :=
      mul_le_mul_of_nonneg_left hPrimitiveBound (by positivity)
    _ = (4*M/(2-q))*R t^(q-2) := by ring
  
end ExtensionPrinciple.Proofs
