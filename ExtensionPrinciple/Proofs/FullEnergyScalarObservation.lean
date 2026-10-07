import ExtensionPrinciple.Proofs.FullEnergyInitialBounds
import ExtensionPrinciple.Proofs.SmallObservationEnergyControl
import ExtensionPrinciple.Proofs.ThresholdRayRadiusStop
import ExtensionPrinciple.Proofs.ThresholdBoundaryForcing
import ExtensionPrinciple.Proofs.SidewaysComparison
import ExtensionPrinciple.Proofs.ScalarSignReversal
import ExtensionPrinciple.Proofs.CylinderBoundaryObservationTransport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! The scalar-dominated branch of the full-energy observation argument,
latest TeX 1563–1587. The small boundary observation is a temporary
contradiction assumption; the source stopping ray and comparison produce the
mass lower bound used against the source energy bound. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

private theorem scalar_dominated_positive_boundary_impossible
    {ui κ K δs : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hLong : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hDeltaPos : 0 ≤ δs) (hDeltaOne : δs ≤ 1) (hDeltaK : δs ≤ 1/K)
    (hDeltaForce : δs ≤ 1/(8*K*(1/2+κ⁻¹)))
    (hDominance : Internal.boundaryTrace C F.m C.a0 <
      C.radius*(Internal.boundaryTrace C F.phi C.a0-c)^2)
    (hInitialNonneg : 0 ≤ radiusCylinderChartShiftedBoundary F C c 0)
    (hObservationSmall : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δs*Internal.shiftedBoundaryEnergy F C c C.a0) :
    False := by
  let m0 : ℝ := Internal.boundaryTrace C F.m C.a0
  let E0 : ℝ := Internal.shiftedBoundaryEnergy F C c C.a0
  let X : ℝ := C.radius*(Internal.boundaryTrace C F.phi C.a0-c)^2
  let D0 : ℝ := 1/2+κ⁻¹
  let P0 : ℝ := radiusCylinderChartShiftedBoundary F C c 0
  let ρ : ℝ := κ/(κ+64*D0)
  have hRadius : 0 < C.radius := hC.2.1
  have hKPos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hD0 : 0 < D0 := by dsimp [D0]; positivity
  have hInitialBounds :=
    source_radiusCylinder_initial_shifted_energy_bounds hSource hC hGeometry hκ hK c
  change 0 ≤ m0 ∧ 0 ≤ E0 ∧ E0 ≤ X/2+m0/κ ∧
    X = P0^2/C.radius ∧ (X ≤ m0 → E0 ≤ D0*m0) ∧
      (m0 < X → E0 ≤ D0*X) at hInitialBounds
  rcases hInitialBounds with
    ⟨hm0,hE0,_,hChartSquare,_,hLargeBound⟩
  have hE0Upper : E0 ≤ D0*X := hLargeBound hDominance
  have hX : 0 < X := lt_of_le_of_lt hm0 hDominance
  have hP0Square : P0^2 = X*C.radius := by
    rw [hChartSquare]
    field_simp [ne_of_gt hRadius]
  have hP02 : (P0/2)^2 = X*C.radius/4 := by
    rw [div_pow,hP0Square]
    norm_num
  have hP0SquarePositive : 0 < P0^2 := by
    rw [hP0Square]
    exact mul_pos hX hRadius
  have hP0Ne : P0 ≠ 0 := by
    intro hZero
    rw [hZero] at hP0SquarePositive
    norm_num at hP0SquarePositive

  have hObservationChart := radiusCylinder_boundaryObservation_chart hSource hC c
  have hSPos : 0 < radiusCylinderBoundaryTime F C C.a1 :=
    (radiusCylinder_chart_boundary_normalization hSource hC).2.1
  have hObservationNonneg : 0 ≤ Internal.boundaryObservation F C c C.a0 C.a1 := by
    rw [← hObservationChart]
    apply intervalIntegral.integral_nonneg hSPos.le
    intro s hs
    simp only [radiusCylinderChartObservationDensity]
    positivity

  have hρDen : 0 < κ+64*D0 := by positivity
  have hρPos : 0 < ρ := by
    dsimp [ρ]
    exact div_pos hκ hρDen
  have hρLt : ρ < 1 := by
    dsimp [ρ]
    apply (div_lt_one hρDen).2
    nlinarith only [hκ,hD0]
  have hρCoefficient : κ*(1/ρ-1)/16 = 4*D0 := by
    dsimp [ρ]
    field_simp [ne_of_gt hκ,ne_of_gt hρDen]
    <;> ring
  have hInverseDifference : 1/(ρ*C.radius)-1/C.radius = (1/ρ-1)/C.radius := by
    field_simp [ne_of_gt hρPos,ne_of_gt hRadius]
    <;> ring
  have hMainCoefficient :
      κ*(P0/2)^2/4*(1/(ρ*C.radius)-1/C.radius) = 4*D0*X := by
    rw [hInverseDifference,hP02]
    calc
      κ*(X*C.radius/4)/4*((1/ρ-1)/C.radius) =
          (κ*(1/ρ-1)/16)*X := by
            field_simp [ne_of_gt hRadius,ne_of_gt hρPos]
            <;> ring
      _ = 4*D0*X := by rw [hρCoefficient]

  have hRadiusStop : ρ*C.radius < C.radius := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hρLt hRadius
  obtain ⟨U,hA0U,hUOuter,hUInterval,hStopPoint,hStopOff,hRadiusAtStop,hTimeBound⟩ :=
    source_radiusCylinder_incoming_ray_radius_stop hSource hC hGeometry
      (mul_pos hρPos hRadius) hRadiusStop hLong
  let T : ℝ := radiusCylinderBoundaryTime F C U
  have hTimeCalc := radiusCylinder_boundaryTime_calculus hSource hC
  have hTimeStart : radiusCylinderBoundaryTime F C C.a0 = 0 := by
    simp [radiusCylinderBoundaryTime]
  have hTInterval : T ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
    refine ⟨?_,?_⟩
    · rw [← hTimeStart]
      exact hTimeCalc.2.2.monotoneOn
        ⟨le_rfl,hC.1.le⟩ hUInterval hUInterval.1
    · exact hTimeCalc.2.2.monotoneOn hUInterval
        ⟨hC.1.le,le_rfl⟩ hUInterval.2
  have hObservationChange :=
    source_radiusCylinder_energy_change_le_observation hSource hC c hTInterval
  have hInverseProps := radiusCylinder_coordinate_inverse_properties hSource hC
  have hInverseAtStop : radiusCylinderOutgoingTimeInverse F C T = U :=
    hInverseProps.2.1.2.2.1 U hUInterval
  have hInverseAtZero : radiusCylinderOutgoingTimeInverse F C 0 = C.a0 := by
    have h := hInverseProps.2.1.2.2.1 C.a0 ⟨le_rfl,hC.1.le⟩
    simpa only [(radiusCylinder_chart_boundary_normalization hSource hC).1] using h
  rw [hInverseAtStop,hInverseAtZero] at hObservationChange
  have hEnergyAtStop := (radiusCylinder_boundaryEnergy_lower_bounds hSource hC c
    hUInterval).1
  have hMassAtStop : F.m U (C.boundary U) ≤ 2*E0 := by
    have hEnergyAtStop' : Internal.shiftedBoundaryEnergy F C c U ≤ E0+
        Internal.boundaryObservation F C c C.a0 C.a1 := by
      have hAbs := abs_le.mp hObservationChange
      dsimp [E0]
      linarith only [hAbs.2]
    calc
      F.m U (C.boundary U) = Internal.boundaryTrace C F.m U := rfl
      _ ≤ Internal.shiftedBoundaryEnergy F C c U := hEnergyAtStop
      _ ≤ E0+Internal.boundaryObservation F C c C.a0 C.a1 := hEnergyAtStop'
      _ ≤ E0+δs*E0 := add_le_add le_rfl hObservationSmall
      _ = (1+δs)*E0 := by ring
      _ ≤ 2*E0 := mul_le_mul_of_nonneg_right (by linarith) hE0

  have hEnergyObsBound :
      Internal.boundaryObservation F C c C.a0 C.a1 ≤ δs*(D0*X) := by
    calc
      Internal.boundaryObservation F C c C.a0 C.a1 ≤ δs*E0 := hObservationSmall
      _ ≤ δs*(D0*X) := mul_le_mul_of_nonneg_left hE0Upper hDeltaPos
  have hRadicandBound : 2*T*Internal.boundaryObservation F C c C.a0 C.a1 ≤
      (P0/2)^2 := by
    have hTimeProduct := mul_le_mul_of_nonneg_right hTimeBound hObservationNonneg
    have hObservationProduct := mul_le_mul_of_nonneg_left hEnergyObsBound
      (mul_nonneg hKPos.le hRadius.le)
    have hDeltaProduct : (8*K*D0)*δs ≤ 1 := by
      calc
        (8*K*D0)*δs = δs*(8*K*D0) := by ring
        _ ≤ 1 := (le_div_iff₀ (by positivity : 0 < 8*K*D0)).1 hDeltaForce
    have hCoefficient : 2*K*δs*D0 ≤ 1/4 := by
      calc
        2*K*δs*D0 = ((8*K*D0)*δs)/4 := by ring
        _ ≤ 1/4 := div_le_div_of_nonneg_right hDeltaProduct (by norm_num)
    calc
      2*T*Internal.boundaryObservation F C c C.a0 C.a1 =
          2*(T*Internal.boundaryObservation F C c C.a0 C.a1) := by ring
      _ ≤ 2*((K*C.radius)*Internal.boundaryObservation F C c C.a0 C.a1) :=
        mul_le_mul_of_nonneg_left hTimeProduct (by norm_num)
      _ ≤ 2*((K*C.radius)*(δs*(D0*X))) :=
        mul_le_mul_of_nonneg_left hObservationProduct (by norm_num)
      _ = (2*K*δs*D0)*P0^2 := by rw [hP0Square]; ring
      _ ≤ (1/4)*P0^2 := mul_le_mul_of_nonneg_right hCoefficient (sq_nonneg P0)
      _ = (P0/2)^2 := by ring
  have hSqrtBound : Real.sqrt
      (2*T*Internal.boundaryObservation F C c C.a0 C.a1) ≤ P0/2 :=
    (Real.sqrt_le_iff).2 ⟨div_nonneg hInitialNonneg (by norm_num),hRadicandBound⟩
  have hInitialHalf : P0/2 ≤ P0-Real.sqrt
      (2*T*Internal.boundaryObservation F C c C.a0 C.a1) := by
    linarith
  have hForcing : ∀ p ∈ sidewaysTimeTriangle T,
      P0/2 ≤ radiusCylinderChartShiftedBoundary F C c p.1 -
        ∫ σ in p.2..p.1, radiusCylinderChartRadialBoundary F C c σ := by
    intro p hp
    have hBoundaryForcing := source_radiusCylinder_chart_boundary_forcing_lower_bound
      hSource hC c hTInterval p hp
    exact hInitialHalf.trans hBoundaryForcing
  have hComparison := source_radiusCylinder_sideways_comparison
    hSource hC hGeometry hStopPoint hStopOff c
    (div_nonneg hInitialNonneg (by norm_num : (0:ℝ) ≤ 2)) hκ.le hForcing
  have hStoppedMassLower := hComparison.2.2.2
  have hStoppedMassLower' :
      4*D0*X-K/2*Internal.boundaryObservation F C c C.a0 C.a1 ≤
        F.m U (C.boundary U) := by
    rw [hRadiusAtStop,hMainCoefficient] at hStoppedMassLower
    exact hStoppedMassLower
  have hKDelta : K*δs ≤ 1 := by
    calc
      K*δs = δs*K := by ring
      _ ≤ 1 := (le_div_iff₀ hKPos).1 hDeltaK
  have hErrorRadial : K/2*Internal.boundaryObservation F C c C.a0 C.a1 ≤
      (1/2)*(D0*X) := by
    have hCoefficient : K/2*δs ≤ 1/2 := by
      calc
        K/2*δs = (K*δs)/2 := by ring
        _ ≤ 1/2 := div_le_div_of_nonneg_right hKDelta (by norm_num)
    calc
      K/2*Internal.boundaryObservation F C c C.a0 C.a1 ≤
          K/2*(δs*(D0*X)) :=
        mul_le_mul_of_nonneg_left hEnergyObsBound (by positivity)
      _ = (K/2*δs)*(D0*X) := by ring
      _ ≤ (1/2)*(D0*X) :=
        mul_le_mul_of_nonneg_right hCoefficient (mul_nonneg hD0.le hX.le)
  have hStrongMass : (7/2)*(D0*X) ≤ F.m U (C.boundary U) := by
    have h : (7/2)*(D0*X) ≤ 4*D0*X-K/2*
        Internal.boundaryObservation F C c C.a0 C.a1 := by
      nlinarith only [hErrorRadial]
    exact le_trans h hStoppedMassLower'
  have hD0X : 0 < D0*X := mul_pos hD0 hX
  nlinarith only [hStrongMass,hMassAtStop,hE0Upper,hD0X]

/-- Once the initial scalar square dominates the mass, a fixed small
observation would force incompatible source mass on a stopped incoming ray. -/
theorem source_radiusCylinder_scalar_dominated_observation
    {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    ∃ δs : ℝ, 0 < δs ∧ δs ≤ 1 ∧
      δs ≤ 1/(8*K*(1/2+κ⁻¹)) ∧ δs ≤ 1/K ∧
      ∀ {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
        (hSource : Internal.SourceSolution (originalTriangle ui) F)
        (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
        (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
        (c : ℝ)
        (hLong : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1),
        Internal.boundaryTrace C F.m C.a0 <
          C.radius*(Internal.boundaryTrace C F.phi C.a0-c)^2 →
        δs*Internal.shiftedBoundaryEnergy F C c C.a0 <
          Internal.boundaryObservation F C c C.a0 C.a1 := by
  have hKPos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let D0 : ℝ := 1/2+κ⁻¹
  have hD0 : 0 < D0 := by dsimp [D0]; positivity
  let δs : ℝ := min (1/K) (1/(8*K*D0))
  have hDeltaPos : 0 < δs := by
    dsimp [δs]
    exact lt_min (by positivity) (by positivity)
  have hDeltaK : δs ≤ 1/K := min_le_left _ _
  have hDeltaForce : δs ≤ 1/(8*K*D0) := min_le_right _ _
  have hDeltaOne : δs ≤ 1 := by
    calc
      δs ≤ 1/K := hDeltaK
      _ ≤ 1 := (div_le_one hKPos).2 hK
  refine ⟨δs,hDeltaPos,hDeltaOne,?_,hDeltaK,?_⟩
  · simpa [D0] using hDeltaForce
  · intro ui F C hSource hC hGeometry c hLong hDominance
    by_contra hNot
    have hObservationSmall : Internal.boundaryObservation F C c C.a0 C.a1 ≤
        δs*Internal.shiftedBoundaryEnergy F C c C.a0 := le_of_not_gt hNot
    let P0 : ℝ := radiusCylinderChartShiftedBoundary F C c 0
    by_cases hSign : 0 ≤ P0
    · exact scalar_dominated_positive_boundary_impossible hSource hC hGeometry
        hκ hK c hLong hDeltaPos.le hDeltaOne hDeltaK
        (by simpa [D0] using hDeltaForce)
        hDominance hSign hObservationSmall
    · have hSourceNeg := source_solution_negatedScalarFields hSource
      have hNegObservation :
          Internal.boundaryObservation (negatedScalarFields F) C (-c) C.a0 C.a1 =
            Internal.boundaryObservation F C c C.a0 C.a1 :=
        boundaryObservation_negatedScalarFields F C c C.a0 C.a1
      have hNegEnergy :
          Internal.shiftedBoundaryEnergy (negatedScalarFields F) C (-c) C.a0 =
            Internal.shiftedBoundaryEnergy F C c C.a0 := by
        dsimp [Internal.shiftedBoundaryEnergy,Internal.boundaryTrace,
          negatedScalarFields,mu]
        ring
      have hNegDominance :
          Internal.boundaryTrace C (negatedScalarFields F).m C.a0 <
            C.radius*(Internal.boundaryTrace C (negatedScalarFields F).phi C.a0-(-c))^2 := by
        have hNegMass : Internal.boundaryTrace C (negatedScalarFields F).m C.a0 =
            Internal.boundaryTrace C F.m C.a0 := rfl
        have hNegShift :
            Internal.boundaryTrace C (negatedScalarFields F).phi C.a0-(-c) =
              -(Internal.boundaryTrace C F.phi C.a0-c) := by
          dsimp [Internal.boundaryTrace,negatedScalarFields]
          ring
        rw [hNegMass,hNegShift,neg_sq]
        exact hDominance
      have hNegInitial :
          0 ≤ radiusCylinderChartShiftedBoundary (negatedScalarFields F) C (-c) 0 := by
        rw [chartShiftedBoundary_negatedScalarFields]
        exact le_of_lt (neg_pos.mpr (lt_of_not_ge hSign))
      have hNegObservationSmall :
          Internal.boundaryObservation (negatedScalarFields F) C (-c) C.a0 C.a1 ≤
            δs*Internal.shiftedBoundaryEnergy (negatedScalarFields F) C (-c) C.a0 := by
        rw [hNegObservation,hNegEnergy]
        exact hObservationSmall
      exact scalar_dominated_positive_boundary_impossible hSourceNeg hC hGeometry
        hκ hK (-c) hLong hDeltaPos.le hDeltaOne hDeltaK
        (by simpa [D0] using hDeltaForce)
        hNegDominance hNegInitial hNegObservationSmall

end ExtensionPrinciple.Proofs
