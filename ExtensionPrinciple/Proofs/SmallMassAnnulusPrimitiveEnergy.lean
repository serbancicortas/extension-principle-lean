import ExtensionPrinciple.Proofs.SmallMassAnnulusCoordinates
import ExtensionPrinciple.Proofs.SmallMassVolterraBoundaryContinuity
import ExtensionPrinciple.Proofs.SmallObservationPrimitiveBound
import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The radial primitive contribution to the annular noise energy, latest
TeX1388–1393. The annulus-size condition is a temporary source branch
condition; the primitive and observation estimates are derived from the
source providers. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The square of the actual radial primitive, divided by radius, has the
source energy bound on the late annulus `[b₀,2b₀]`. -/
theorem source_radiusCylinder_small_observation_annulus_primitive_energy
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
    (hSize : 64*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ C.radius) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let b₀ := 32*M
    let γ := radiusCylinderChartAxisTime F C s
    let row := radiusCylinderChartRadius F C s
    let inv := closedIntervalCoordinateInverse γ s row
    let E := Internal.boundaryObservation F C c C.a0 C.a1
    let D := fun R => ∫ σ in γ..inv R, radiusCylinderChartRadialBoundary F C c σ
    (∫ R in b₀..2*b₀, (D R/R)^2) ≤ K*Real.log 2*E := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b₀ := 32*M
  let γ := radiusCylinderChartAxisTime F C s
  let row := radiusCylinderChartRadius F C s
  let inv := closedIntervalCoordinateInverse γ s row
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let D : ℝ → ℝ := fun R =>
    ∫ σ in γ..inv R, radiusCylinderChartRadialBoundary F C c σ
  change (∫ R in b₀..2*b₀, (D R/R)^2) ≤ K*Real.log 2*E

  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  have hSizeM : 64*M ≤ C.radius := by simpa only [M] using hSize
  have h2b₀ : 2*b₀ ≤ C.radius := by
    dsimp [b₀]
    nlinarith [hSizeM]
  have hb₀le2 : b₀ ≤ 2*b₀ := by linarith [hb₀]
  have hSizeCoordinates : b₀ ≤ C.radius := hb₀le2.trans h2b₀
  have hCoordinates := source_radiusCylinder_small_observation_annulus_coordinates
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate
    hSizeCoordinates
  let I := Set.Icc b₀ (2*b₀)
  have hI : I ⊆ Set.Icc b₀ C.radius := by
    intro R hR
    exact ⟨hR.1,hR.2.trans h2b₀⟩
  have hDContinuousOn : ContinuousOn D I := by
    have hPrimitive := source_smallMassVolterraRegion_charge_and_radialPrimitive_continuousOn
      hSource hC hGeometry hK hb₀ c
    have hMap : ContinuousOn (fun R => (s,inv R)) I :=
      continuousOn_const.prodMk (hCoordinates.2.2.1.mono hI)
    have hMapRegion : Set.MapsTo (fun R => (s,inv R)) I
        (smallMassVolterraRegion ui F C K b₀) := by
      intro R hR
      exact (hCoordinates.2.1 R (hI hR)).2.2
    change ContinuousOn
      ((fun p : Point =>
        ∫ σ in radiusCylinderChartAxisTime F C p.1..p.2,
          radiusCylinderChartRadialBoundary F C c σ) ∘
        (fun R => (s,inv R))) I
    exact hPrimitive.2.comp hMap hMapRegion
  have hRadiusPositive : ∀ R ∈ I, 0 < R := by
    intro R hR
    exact lt_of_lt_of_le hb₀ hR.1
  have hRatioContinuous : ContinuousOn (fun R => D R/R) I :=
    hDContinuousOn.div continuousOn_id (fun R hR => ne_of_gt (hRadiusPositive R hR))
  have hLeftContinuous : ContinuousOn (fun R => (D R/R)^2) I :=
    hRatioContinuous.pow 2
  have hRightContinuous : ContinuousOn (fun R => K*E/R) I :=
    continuousOn_const.div continuousOn_id
      (fun R hR => ne_of_gt (hRadiusPositive R hR))

  have hT : 0 ≤ radiusCylinderBoundaryTime F C C.a1 :=
    (radiusCylinder_coordinate_inverse_properties hSource hC).1.1.le
  have hObservationBudget := radiusCylinder_chartObservation_partial_radial_budget
    hSource hC c ⟨hT,le_rfl⟩
  have hObservationNonneg : 0 ≤ E :=
    (intervalIntegral.integral_nonneg hT
      (fun σ _ => sq_nonneg (radiusCylinderChartRadialBoundary F C c σ))).trans
        hObservationBudget
  have hKNonneg : 0 ≤ K := zero_le_one.trans hK
  have hPointwise : ∀ R ∈ I, (D R/R)^2 ≤ K*E/R := by
    intro R hR
    have hRCoordinates : R ∈ Set.Icc b₀ C.radius := hI hR
    have hAt := hCoordinates.2.1 R hRCoordinates
    have hChart := hAt.2.2.1
    have hRadiusPositiveC : 0 < C.radius := hC.2.1
    have hLateK : K*C.radius ≤ s := by
      have hStep : K*C.radius ≤ (K+2)*C.radius := by nlinarith [hRadiusPositiveC]
      exact hStep.trans hLate
    have hPrimitiveBound := source_radiusCylinder_late_boundary_primitive_bound
      hSource hC hGeometry hK c hChart hLateK
    have hRight : radiusCylinderChartRadius F C s (inv R) = R := by
      simpa only [row] using hAt.2.1
    change |D R| ≤ Real.sqrt (K*radiusCylinderChartRadius F C s (inv R)*E)
      at hPrimitiveBound
    rw [hRight] at hPrimitiveBound
    have hProductNonneg : 0 ≤ K*R*E :=
      mul_nonneg (mul_nonneg hKNonneg (hRadiusPositive R hR).le) hObservationNonneg
    have hPrimitiveSquare : (D R)^2 ≤ K*R*E := by
      have hSq := (sq_le_sq₀ (abs_nonneg (D R)) (Real.sqrt_nonneg _)).2
        hPrimitiveBound
      simpa only [sq_abs,Real.sq_sqrt hProductNonneg] using hSq
    have hDivSquare := div_le_div_of_nonneg_right hPrimitiveSquare (sq_nonneg R)
    calc
      (D R/R)^2 = (D R)^2/R^2 := by rw [div_pow]
      _ ≤ (K*R*E)/R^2 := hDivSquare
      _ = K*E/R := by field_simp [ne_of_gt (hRadiusPositive R hR)] <;> ring

  have hAnnulus : b₀ ≤ 2*b₀ := by linarith [hb₀]
  have hLeftIntegrable : IntervalIntegrable (fun R => (D R/R)^2)
      volume b₀ (2*b₀) :=
    hLeftContinuous.intervalIntegrable_of_Icc hAnnulus
  have hRightIntegrable : IntervalIntegrable (fun R => K*E/R)
      volume b₀ (2*b₀) :=
    hRightContinuous.intervalIntegrable_of_Icc hAnnulus
  have hComparison := intervalIntegral.integral_mono_on hAnnulus
    hLeftIntegrable hRightIntegrable hPointwise
  have hRightIntegral :
      (∫ R in b₀..2*b₀, K*E/R) = K*E*Real.log 2 := by
    calc
      (∫ R in b₀..2*b₀, K*E/R) =
          ∫ R in b₀..2*b₀, K*E*(1/R) := by
        apply intervalIntegral.integral_congr
        intro R _
        rw [div_eq_mul_one_div]
      _ = K*E*(∫ R in b₀..2*b₀, 1/R) := by
        rw [intervalIntegral.integral_const_mul]
      _ = K*E*Real.log 2 := by
        rw [integral_one_div_of_pos hb₀ (by positivity)]
        congr 1
        field_simp [ne_of_gt hb₀]
  rw [hRightIntegral] at hComparison
  calc
    (∫ R in b₀..2*b₀, (D R/R)^2) ≤ K*E*Real.log 2 := hComparison
    _ = K*Real.log 2*E := by ring

end ExtensionPrinciple.Proofs
