import ExtensionPrinciple.Proofs.ThresholdBoundaryForcing
import ExtensionPrinciple.Proofs.ThresholdRayRadiusStop
import ExtensionPrinciple.Proofs.SidewaysComparison
import ExtensionPrinciple.Proofs.ThresholdLargeScalarAlgebra
import ExtensionPrinciple.Proofs.CylinderBoundaryObservationTransport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! The positive large-scalar branch of the threshold argument, latest
TeX1109–1148. The branch inequalities are discharged by the full threshold
proof; none is an added hypothesis of a frozen statement. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_radiusCylinder_large_positive_boundary_impossible
    {ui κ η K : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hη : 0 < η) (hK : 1 ≤ K) (c : ℝ)
    (hBudget : K * C.radius ≤
      Internal.boundaryDuration F C C.a0 C.a1)
    (hInitial : η * C.radius ≤ radiusCylinderChartShiftedBoundary F C c 0)
    (hSmallObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      η ^ 2 / (16 * K) * C.radius)
    (hEnergy : K * Internal.boundaryObservation F C c C.a0 C.a1 ≤ C.radius) :
    False := by
  let ρ := thresholdStoppingRatio κ η
  have hρ := thresholdStoppingRatio_bounds hκ hη
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hRadiusStop : ρ * C.radius < C.radius :=
    by simpa [ρ] using mul_lt_mul_of_pos_right hρ.2 hC.2.1
  obtain ⟨U,hA0U,hUOuter,hUInterval,hEnd,hEndOff,hRadiusAtStop,hTimeBound⟩ :=
    source_radiusCylinder_incoming_ray_radius_stop hSource hC hGeometry
      (mul_pos hρ.1 hC.2.1) hRadiusStop hBudget
  let T := radiusCylinderBoundaryTime F C U
  have hTimeCalc := radiusCylinder_boundaryTime_calculus hSource hC
  have hTimeStart : radiusCylinderBoundaryTime F C C.a0 = 0 := by
    simp [radiusCylinderBoundaryTime]
  have hTimeInterval :
      T ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
    refine ⟨?_, ?_⟩
    · rw [← hTimeStart]
      exact hTimeCalc.2.2.monotoneOn
        ⟨le_rfl,hC.1.le⟩ hUInterval hUInterval.1
    · exact hTimeCalc.2.2.monotoneOn hUInterval
        ⟨hC.1.le,le_rfl⟩ hUInterval.2
  have hObservationChart := radiusCylinder_boundaryObservation_chart hSource hC c
  have hObservationNonneg :
      0 ≤ Internal.boundaryObservation F C c C.a0 C.a1 := by
    rw [← hObservationChart]
    apply intervalIntegral.integral_nonneg (hTimeInterval.1.trans hTimeInterval.2)
    intro s hs
    simp only [radiusCylinderChartObservationDensity]
    positivity
  have hTE : T * Internal.boundaryObservation F C c C.a0 C.a1 ≤
      (K * C.radius) * (η ^ 2 / (16 * K) * C.radius) := by
    calc
      T * Internal.boundaryObservation F C c C.a0 C.a1 ≤
          (K * C.radius) * Internal.boundaryObservation F C c C.a0 C.a1 :=
        mul_le_mul_of_nonneg_right hTimeBound hObservationNonneg
      _ ≤ (K * C.radius) * (η ^ 2 / (16 * K) * C.radius) :=
        mul_le_mul_of_nonneg_left hSmallObservation
          (mul_nonneg hKpos.le hC.2.1.le)
  have hSmallRadicand :
      2 * T * Internal.boundaryObservation F C c C.a0 C.a1 ≤
        (η * C.radius / 2) ^ 2 := by
    calc
      2 * T * Internal.boundaryObservation F C c C.a0 C.a1 =
          2 * (T * Internal.boundaryObservation F C c C.a0 C.a1) := by ring
      _ ≤ 2 * ((K * C.radius) * (η ^ 2 / (16 * K) * C.radius)) :=
        mul_le_mul_of_nonneg_left hTE (by norm_num)
      _ = (η * C.radius) ^ 2 / 8 := by
        field_simp [ne_of_gt hKpos]
        ring
      _ ≤ (η * C.radius / 2) ^ 2 := by
        nlinarith only [sq_nonneg (η * C.radius)]
  have hEtaLPos : 0 < η * C.radius := mul_pos hη hC.2.1
  have hSqrtBound : Real.sqrt
      (2 * T * Internal.boundaryObservation F C c C.a0 C.a1) ≤
        η * C.radius / 2 :=
    (Real.sqrt_le_iff).2 ⟨(div_pos hEtaLPos (by norm_num)).le, hSmallRadicand⟩
  have hInitialHalf : η * C.radius / 2 ≤
      radiusCylinderChartShiftedBoundary F C c 0 - Real.sqrt
        (2 * T * Internal.boundaryObservation F C c C.a0 C.a1) := by
    linarith
  have hForcing : ∀ p ∈ sidewaysTimeTriangle T,
      η * C.radius / 2 ≤ radiusCylinderChartShiftedBoundary F C c p.1 -
        ∫ σ in p.2..p.1, radiusCylinderChartRadialBoundary F C c σ := by
    intro p hp
    have hBoundaryForcing := source_radiusCylinder_chart_boundary_forcing_lower_bound
      hSource hC c hTimeInterval p hp
    exact hInitialHalf.trans hBoundaryForcing
  have hComparison := source_radiusCylinder_sideways_comparison
    hSource hC hGeometry hEnd hEndOff c
    (div_nonneg hEtaLPos.le (by norm_num : (0:ℝ) ≤ 2))
    hκ.le hForcing
  have hMassLower := hComparison.2.2.2
  rw [hRadiusAtStop] at hMassLower
  have hBoundary := hC.2.2 U hUInterval
  have hSigns := hSource.2.2.1 (U,C.boundary U) hBoundary.1.1
  have hMuRatio := mu_eq_mass_ratio_on hSource hBoundary.1.1
  rw [hBoundary.2] at hMuRatio
  rw [hMuRatio] at hSigns
  have hUntrapped : 2 * F.m U (C.boundary U) < C.radius :=
    (div_lt_one hC.2.1).1 hSigns.2.2.2
  exact threshold_large_scalar_mass_contradiction hκ hη hC.2.1
    (by rfl) hEnergy (by simpa [ρ] using hMassLower) hUntrapped

end ExtensionPrinciple.Proofs
