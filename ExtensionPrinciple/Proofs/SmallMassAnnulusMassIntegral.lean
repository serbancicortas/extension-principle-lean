import ExtensionPrinciple.Proofs.SmallMassRadialMassDerivative
import ExtensionPrinciple.Proofs.SmallMassAnnulusCoordinates
import ExtensionPrinciple.Proofs.SmallObservationInteriorMass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Radial mass integration on the exact late annulus, latest TeX1388–1398.
The annulus size condition is the temporary source-branch condition from
P14d; all continuity, derivative, and interior mass bounds are derived from
the source and accepted chart calculus. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The pulled-back mass and its actual radial density are continuous on the
late annulus, and the source mass law gives the ordinary radial derivative at
every point of that closed interval. -/
theorem source_radiusCylinder_small_observation_annulus_mass_calculus
    {ui κ K δ s : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    (hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1))
    (hLate : (K+2)*C.radius ≤ s)
    (hSize : 32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ C.radius) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let b0 := 32*M
    let γ := radiusCylinderChartAxisTime F C s
    let row := radiusCylinderChartRadius F C s
    let inv := closedIntervalCoordinateInverse γ s row
    let I := Set.Icc b0 C.radius
    let mpull := fun R => radiusCylinderChartMass F C s (inv R)
    let u := radiusCylinderOutgoingTimeInverse F C s
    let v := radiusCylinderIncomingTimeInverse F C
    let density := fun R =>
      (1-mu F u (v (inv R)))*(scalarRatio F u (v (inv R)))^2/2
    ContinuousOn mpull I ∧ ContinuousOn density I ∧
      ∀ R ∈ I, HasDerivWithinAt mpull (density R) I R := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let γ := radiusCylinderChartAxisTime F C s
  let row := radiusCylinderChartRadius F C s
  let inv := closedIntervalCoordinateInverse γ s row
  let I := Set.Icc b0 C.radius
  let mpull := fun R => radiusCylinderChartMass F C s (inv R)
  let u := radiusCylinderOutgoingTimeInverse F C s
  let v := radiusCylinderIncomingTimeInverse F C
  let density := fun R =>
    (1-mu F u (v (inv R)))*(scalarRatio F u (v (inv R)))^2/2
  change ContinuousOn mpull I ∧ ContinuousOn density I ∧
    ∀ R ∈ I, HasDerivWithinAt mpull (density R) I R

  have hb0 : 0 < b0 := by dsimp [b0,M]; positivity
  have hCoordinates := source_radiusCylinder_small_observation_annulus_coordinates
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate hSize
  have hMap : ContinuousOn (fun R => radiusCylinderChartInverse F C (s,inv R)) I :=
    hCoordinates.2.2.2.1
  have hOff : ∀ R ∈ I,
      radiusCylinderChartInverse F C (s,inv R) ∈ (originalTriangle ui).offAxis :=
    hCoordinates.2.2.2.2
  have hPoint : ∀ R ∈ I,
      radiusCylinderChartInverse F C (s,inv R) ∈ (originalTriangle ui).points :=
    fun R hR => (hOff R hR).1
  have hMassContinuous : ContinuousOn mpull I := by
    change ContinuousOn
      ((fun p : Point => F.m p.1 p.2) ∘
        (fun R => radiusCylinderChartInverse F C (s,inv R))) I
    exact hSource.2.1.2.1.comp hMap hPoint
  have hMuContinuous :
      ContinuousOn (fun R => mu F u (v (inv R))) I := by
    have hMuJoint := hSource.2.1.2.2.1
    have hPointMap : ContinuousOn
        (fun R => radiusCylinderChartInverse F C (s,inv R)) I := hMap
    have hMuComp := hMuJoint.comp hPointMap hPoint
    simpa only [Function.comp_def,radiusCylinderChartInverse,u,v] using hMuComp
  have hScalarContinuous :
      ContinuousOn (fun R => scalarRatio F u (v (inv R))) I := by
    have hScalarJoint := (source_ratios_C1On hSource).1.continuousOn
    have hScalarComp := hScalarJoint.comp hMap hPoint
    simpa only [Function.comp_def,radiusCylinderChartInverse,u,v] using hScalarComp
  have hDensityContinuous : ContinuousOn density I := by
    change ContinuousOn
      (fun R => (1-mu F u (v (inv R))) *
        (scalarRatio F u (v (inv R)))^2 / 2) I
    exact ((continuousOn_const.sub hMuContinuous).mul
      (hScalarContinuous.pow 2)).div_const 2
  have hDensityDerivative : ∀ R ∈ I,
      HasDerivWithinAt mpull (density R) I R := by
    intro R hR
    have hAt := hCoordinates.2.1 R hR
    have hImage : row '' {x | (s,x) ∈ smallMassVolterraRegion ui F C K b0} = I :=
      hCoordinates.1
    have hRight : row (inv R) = R := hAt.2.1
    have hSourceDerivative := source_smallMassVolterra_chartMass_radial_derivative
      hSource hC hb0 hAt.2.2
    change HasDerivWithinAt
      (fun x => radiusCylinderChartMass F C s
        (closedIntervalCoordinateInverse γ s row x))
      ((1-mu F u (v (inv R)))*(scalarRatio F u (v (inv R)))^2/2)
      (row '' {x | (s,x) ∈ smallMassVolterraRegion ui F C K b0})
      (row (inv R)) at hSourceDerivative
    rw [hImage] at hSourceDerivative
    rw [hRight] at hSourceDerivative
    change HasDerivWithinAt mpull (density R) I R
    exact hSourceDerivative
  exact ⟨hMassContinuous,hDensityContinuous,hDensityDerivative⟩

/-- The mass gained across any subannulus is exactly the integral of its
source radial density, and lies between zero and the source interior mass cap. -/
theorem source_radiusCylinder_small_observation_annulus_mass_integral
    {ui κ K δ s : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    (hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1))
    (hLate : (K+2)*C.radius ≤ s)
    (hSize : 32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ C.radius) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let b0 := 32*M
    let γ := radiusCylinderChartAxisTime F C s
    let row := radiusCylinderChartRadius F C s
    let inv := closedIntervalCoordinateInverse γ s row
    let I := Set.Icc b0 C.radius
    let mpull := fun R => radiusCylinderChartMass F C s (inv R)
    let u := radiusCylinderOutgoingTimeInverse F C s
    let v := radiusCylinderIncomingTimeInverse F C
    let density := fun R =>
      (1-mu F u (v (inv R)))*(scalarRatio F u (v (inv R)))^2/2
    ∀ α β, b0 ≤ α → α ≤ β → β ≤ C.radius →
      (∫ R in α..β, density R) = mpull β-mpull α ∧
      0 ≤ ∫ R in α..β, density R ∧
      (∫ R in α..β, density R) ≤ M := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let γ := radiusCylinderChartAxisTime F C s
  let row := radiusCylinderChartRadius F C s
  let inv := closedIntervalCoordinateInverse γ s row
  let I := Set.Icc b0 C.radius
  let mpull := fun R => radiusCylinderChartMass F C s (inv R)
  let u := radiusCylinderOutgoingTimeInverse F C s
  let v := radiusCylinderIncomingTimeInverse F C
  let density := fun R =>
    (1-mu F u (v (inv R)))*(scalarRatio F u (v (inv R)))^2/2
  change ∀ α β, b0 ≤ α → α ≤ β → β ≤ C.radius →
    (∫ R in α..β, density R) = mpull β-mpull α ∧
    0 ≤ ∫ R in α..β, density R ∧
    (∫ R in α..β, density R) ≤ M
  have hRegularity := source_radiusCylinder_small_observation_annulus_mass_calculus
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate hSize
  have hCoordinates := source_radiusCylinder_small_observation_annulus_coordinates
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate hSize
  have hBijection := radiusCylinder_chart_bijection hSource hC
  intro α β hα hαβ hβ
  have hαI : α ∈ I := ⟨hα,hαβ.trans hβ⟩
  have hβI : β ∈ I := ⟨hα.trans hαβ,hβ⟩
  have hSubinterval : Set.Icc α β ⊆ I := by
    intro R hR
    exact ⟨hα.trans hR.1,hR.2.trans hβ⟩
  have hMassContinuous : ContinuousOn mpull (Set.Icc α β) :=
    hRegularity.1.mono hSubinterval
  have hDensityContinuous : ContinuousOn density (Set.Icc α β) :=
    hRegularity.2.1.mono hSubinterval
  have hDerivative : ∀ R ∈ Set.Ioo α β, HasDerivAt mpull (density R) R := by
    intro R hR
    have hRI : R ∈ I := hSubinterval ⟨hR.1.le,hR.2.le⟩
    have hInteriorI : R ∈ Set.Ioo b0 C.radius := by
      exact ⟨lt_of_le_of_lt hα hR.1,lt_of_lt_of_le hR.2 hβ⟩
    exact (hRegularity.2.2 R hRI).hasDerivAt
      (Icc_mem_nhds hInteriorI.1 hInteriorI.2)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hαβ hMassContinuous hDerivative
    (hDensityContinuous.intervalIntegrable_of_Icc hαβ)
  have hIntegralEq : (∫ R in α..β, density R) = mpull β-mpull α := hFTC
  have hMassAt : ∀ R ∈ I, 0 ≤ mpull R ∧ mpull R ≤ M := by
    intro R hR
    have hCoord := hCoordinates.2.1 R hR
    have hRegion : (s,inv R) ∈ smallMassVolterraRegion ui F C K b0 :=
      hCoord.2.2
    have hChart : (s,inv R) ∈ radiusCylinderChartPoints (originalTriangle ui) F C :=
      hRegion.1
    have hOld := hBijection.2 (s,inv R) hChart
    have hMassPoint := source_radiusCylinder_small_observation_interior_mass_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
      (radiusCylinderChartInverse F C (s,inv R)) hOld.1
    change 0 ≤ mpull R ∧ mpull R ≤ M
    simpa only [mpull,radiusCylinderChartMass,radiusCylinderChartInverse,M] using hMassPoint
  have hDensityNonneg : ∀ R ∈ I, 0 ≤ density R := by
    intro R hR
    have hCoord := hCoordinates.2.1 R hR
    have hRegion : (s,inv R) ∈ smallMassVolterraRegion ui F C K b0 :=
      hCoord.2.2
    have hChart : (s,inv R) ∈ radiusCylinderChartPoints (originalTriangle ui) F C :=
      hRegion.1
    have hOld := hBijection.2 (s,inv R) hChart
    have hGap := hGeometry.1
      (radiusCylinderOutgoingTimeInverse F C s,
        radiusCylinderIncomingTimeInverse F C (inv R)) hOld.1
    have hMargin : 0 ≤ 1-mu F u (v (inv R)) :=
      le_trans hκ.le hGap
    change 0 ≤ (1-mu F u (v (inv R))) *
      (scalarRatio F u (v (inv R)))^2 / 2
    exact div_nonneg (mul_nonneg hMargin (sq_nonneg _)) (by norm_num)
  have hIntegralNonneg : 0 ≤ ∫ R in α..β, density R :=
    intervalIntegral.integral_nonneg hαβ
      (fun R hR => hDensityNonneg R (hSubinterval hR))
  have hIntegralUpper : (∫ R in α..β, density R) ≤ M := by
    rw [hIntegralEq]
    exact (sub_le_self _ (hMassAt α hαI).1).trans (hMassAt β hβI).2
  exact ⟨hIntegralEq,hIntegralNonneg,hIntegralUpper⟩

end ExtensionPrinciple.Proofs
