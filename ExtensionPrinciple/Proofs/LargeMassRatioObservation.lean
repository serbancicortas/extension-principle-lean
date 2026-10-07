import ExtensionPrinciple.Proofs.CylinderDurationPrefix
import ExtensionPrinciple.Proofs.ThresholdOriginalObservation
import ExtensionPrinciple.Proofs.ThresholdObservationConstants
import ExtensionPrinciple.Proofs.CylinderChartNormalization
import ExtensionPrinciple.Proofs.ReducedIdentities
import Mathlib.Tactic

/-! The large-initial-mass branch of the final observation argument,
latest TeX 1539–1543. The prescribed threshold interval is realized by an
actual source-cylinder prefix; its observation is bounded by the full one. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- If the initial mass-to-radius ratio is above the fixed threshold, the
literal threshold observation on a duration-matched prefix forces the full
boundary observation to be large. -/
theorem source_radiusCylinder_large_mass_ratio_observation
    {ui κ K epsilon₀ : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (hepsilon₀ : 0 < epsilon₀) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hRatio : epsilon₀ ≤ Internal.boundaryTrace C F.m C.a0/C.radius)
    (hDuration :
      thresholdObservationDuration (κ/8) K (2*epsilon₀)*C.radius ≤
        Internal.boundaryDuration F C C.a0 C.a1) :
    let m₀ := Internal.boundaryTrace C F.m C.a0
    let delta := κ/8
    let c0 := thresholdPreliminaryFluxConstant delta
    let epsilon := 2*epsilon₀
    let D := thresholdObservationDuration delta K epsilon
    let eta := thresholdObservationAmplitude c0 epsilon D
    let e := thresholdObservationScale c0 epsilon K D eta
    2*e*m₀ < Internal.boundaryObservation F C c C.a0 C.a1 := by
  let m₀ : ℝ := Internal.boundaryTrace C F.m C.a0
  let delta : ℝ := κ/8
  let c0 : ℝ := thresholdPreliminaryFluxConstant delta
  let epsilon : ℝ := 2*epsilon₀
  let D : ℝ := thresholdObservationDuration delta K epsilon
  let eta : ℝ := thresholdObservationAmplitude c0 epsilon D
  let e : ℝ := thresholdObservationScale c0 epsilon K D eta
  change 2*e*m₀ < Internal.boundaryObservation F C c C.a0 C.a1

  have hRadius : 0 < C.radius := hC.2.1
  have hDelta : 0 < delta := by dsimp [delta]; positivity
  have hC0 : 0 < c0 := by
    dsimp [c0]
    exact (threshold_preliminary_flux_constant_bounds hDelta).1
  have hEpsilon : 0 < epsilon := by dsimp [epsilon]; positivity
  have hThresholdConstants :=
    thresholdObservationConstants_properties hDelta hC0 hK hEpsilon
  rcases hThresholdConstants with
    ⟨_,hDpos,_,_,_,_,_,hepos,_,_,_⟩

  let d : ℝ := D*C.radius
  have hd : 0 < d := mul_pos hDpos hRadius
  have hdLe : d ≤ Internal.boundaryDuration F C C.a0 C.a1 := by
    simpa only [d,D,delta,epsilon] using hDuration
  obtain ⟨Cprefix,hPrefixStart,hPrefixRadius,hPrefixBoundary,hPrefixEnd,
      hPrefixC,hPrefixGeometry,hPrefixDuration,hPrefixMass,hPrefixObservation⟩ :=
    source_radiusCylinder_duration_prefix hSource hC hGeometry hd hdLe

  have hLowerOuter :
      epsilon ≤ 2*Internal.boundaryTrace C F.m C.a0/C.radius := by
    dsimp [epsilon]
    calc
      2*epsilon₀ ≤ 2*(Internal.boundaryTrace C F.m C.a0/C.radius) :=
        mul_le_mul_of_nonneg_left hRatio (by norm_num)
      _ = 2*Internal.boundaryTrace C F.m C.a0/C.radius := by ring
  have hLowerPrefix :
      epsilon ≤ 2*Internal.boundaryTrace Cprefix F.m Cprefix.a0/Cprefix.radius := by
    rw [hPrefixMass,hPrefixRadius]
    exact hLowerOuter

  have hBoundaryPoint := hC.2.2 C.a0 ⟨le_rfl,hC.1.le⟩
  have hMassRatio : mu F C.a0 (C.boundary C.a0) =
      2*Internal.boundaryTrace C F.m C.a0/C.radius := by
    rw [mu_eq_mass_ratio_on hSource hBoundaryPoint.1.1,hBoundaryPoint.2]
    rfl
  have hGeometryGap : κ ≤ 1-mu F C.a0 (C.boundary C.a0) :=
    hGeometry.1 (C.a0,C.boundary C.a0)
      ⟨hBoundaryPoint.1.1,⟨le_rfl,hC.1.le⟩,hBoundaryPoint.2.le⟩
  have hUpperOuter :
      2*Internal.boundaryTrace C F.m C.a0/C.radius ≤ 1-κ := by
    rw [← hMassRatio]
    linarith only [hGeometryGap]
  have hUpperPrefix :
      2*Internal.boundaryTrace Cprefix F.m Cprefix.a0/Cprefix.radius ≤ 1-κ := by
    rw [hPrefixMass,hPrefixRadius]
    exact hUpperOuter

  have hSourceUntrapped :
      2*Internal.boundaryTrace C F.m C.a0/C.radius < 1 := by
    rw [← hMassRatio]
    exact (hSource.2.2.1 (C.a0,C.boundary C.a0) hBoundaryPoint.1.1).2.2.2
  have hMassRadius : 2*m₀ < C.radius := by
    have hMul := (div_lt_iff₀ hRadius).mp hSourceUntrapped
    simpa only [one_mul,m₀] using hMul

  have hPrefixThresholdDuration :
      Internal.boundaryDuration F Cprefix Cprefix.a0 Cprefix.a1 =
        thresholdObservationDuration (κ/8) K epsilon*Cprefix.radius := by
    calc
      Internal.boundaryDuration F Cprefix Cprefix.a0 Cprefix.a1 = d :=
        hPrefixDuration
      _ = thresholdObservationDuration (κ/8) K epsilon*Cprefix.radius := by
        dsimp [d,D,delta]
        rw [hPrefixRadius]
  have hThreshold := source_radiusCylinder_threshold_observation
    hSource hPrefixC hPrefixGeometry hκ hK hEpsilon
    hLowerPrefix hUpperPrefix hPrefixThresholdDuration c
  change e*Cprefix.radius <
    Internal.boundaryObservation F Cprefix c Cprefix.a0 Cprefix.a1 at hThreshold

  have hScaledMass : 2*e*m₀ < e*C.radius := by
    calc
      2*e*m₀ = e*(2*m₀) := by ring
      _ < e*C.radius := mul_lt_mul_of_pos_left hMassRadius hepos
  calc
    2*e*m₀ < e*C.radius := hScaledMass
    _ = e*Cprefix.radius := by rw [hPrefixRadius]
    _ < Internal.boundaryObservation F Cprefix c Cprefix.a0 Cprefix.a1 := hThreshold
    _ ≤ Internal.boundaryObservation F C c C.a0 C.a1 := hPrefixObservation c

end ExtensionPrinciple.Proofs
