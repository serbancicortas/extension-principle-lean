import ExtensionPrinciple.Proofs.FullEnergyInitialBounds
import ExtensionPrinciple.Proofs.FullEnergyScalarObservation
import ExtensionPrinciple.Proofs.UniformOriginalObservation
import ExtensionPrinciple.Proofs.CylinderDurationPrefix
import ExtensionPrinciple.Proofs.CylinderSourceNormalization
import ExtensionPrinciple.Proofs.CylinderGeometryNormalization
import ExtensionPrinciple.Proofs.CylinderIntegralTranslation
import ExtensionPrinciple.Proofs.CylinderBoundaryObservationTransport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! The full-energy observation statement, latest TeX 1547–1587. The
small-mass and scalar-dominated branches use the already proved source
producers; the arbitrary-domain scalar branch is normalized by the actual
label-translation identities. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Uniform boundary observation controls the full initial shifted energy on
one interval, for every scalar shift and every source domain. -/
theorem source_radiusCylinder_full_energy_observation
    {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    ∃ Cobs δE : ℝ, 0 < Cobs ∧ 0 < δE ∧ δE ≤ 1 ∧
      ∀ {D : TriangleDomain} {F : NullFields} {C : Internal.RadiusCylinder}
        (hSource : Internal.SourceSolution D F)
        (hC : Internal.IsRadiusCylinder D F C)
        (hGeometry : Internal.CylinderGeometry D F C κ K)
        (hDuration : Internal.boundaryDuration F C C.a0 C.a1 = Cobs*C.radius)
        (c : ℝ),
        δE*Internal.shiftedBoundaryEnergy F C c C.a0 ≤
          Internal.boundaryObservation F C c C.a0 C.a1 := by
  have hUniform : Internal.uniformMassObservation := uniformMassObservation_proved
  rcases hUniform κ K hκ hK with
    ⟨C₀,δm,hC₀,hδm,hMassObservation⟩
  obtain ⟨δs,hδs,hδsOne,hδsForce,hδsK,hScalarBranch⟩ :=
    source_radiusCylinder_scalar_dominated_observation hκ hK
  let D₀ : ℝ := 1/2+κ⁻¹
  let Cobs : ℝ := max C₀ (K+4)
  let δE : ℝ := min 1 (min (δm/D₀) δs)
  have hD₀ : 0 < D₀ := by dsimp [D₀]; positivity
  have hMassRatioPos : 0 < δm/D₀ := div_pos hδm hD₀
  have hCobs : 0 < Cobs := by
    dsimp [Cobs]
    exact lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hδEPos : 0 < δE := by
    dsimp [δE]
    exact lt_min (by norm_num) (lt_min hMassRatioPos hδs)
  have hδEOne : δE ≤ 1 := min_le_left _ _
  have hδEMass : δE ≤ δm/D₀ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδEScalar : δE ≤ δs :=
    (min_le_right _ _).trans (min_le_right _ _)

  refine ⟨Cobs,δE,hCobs,hδEPos,hδEOne,?_⟩
  intro D F C hSource hC hGeometry hDuration c
  let m₀ : ℝ := Internal.boundaryTrace C F.m C.a0
  let E₀ : ℝ := Internal.shiftedBoundaryEnergy F C c C.a0
  have hObservationChart := radiusCylinder_boundaryObservation_chart hSource hC c
  have hBoundaryTimePos : 0 < radiusCylinderBoundaryTime F C C.a1 :=
    (radiusCylinder_chart_boundary_normalization hSource hC).2.1
  have hObservationNonneg : 0 ≤ Internal.boundaryObservation F C c C.a0 C.a1 := by
    rw [← hObservationChart]
    apply intervalIntegral.integral_nonneg hBoundaryTimePos.le
    intro s hs
    simp only [radiusCylinderChartObservationDensity]
    positivity

  let a : ℝ := D.endpoint
  let F' : NullFields := translatedFields a F
  let C' : Internal.RadiusCylinder := translatedCylinder a C
  have hSource' :
      Internal.SourceSolution (originalTriangle (D.initial-D.endpoint)) F' :=
    source_solution_original_normalization hSource
  have hC' :
      Internal.IsRadiusCylinder (originalTriangle (D.initial-D.endpoint)) F' C' :=
    radiusCylinder_original_normalization hC
  have hGeometry' :
      Internal.CylinderGeometry (originalTriangle (D.initial-D.endpoint)) F' C' κ K :=
    cylinderGeometry_original_normalization hGeometry
  have hEnergyTranslation :
      Internal.shiftedBoundaryEnergy F' C' c C'.a0 = E₀ := by
    have hMuTrace : Internal.boundaryTrace C' (mu F') C'.a0 =
        Internal.boundaryTrace C (mu F) C.a0 := by
      change mu (translatedFields a F) (C.a0-a)
        (C.boundary ((C.a0-a)+a)-a) = mu F C.a0 (C.boundary C.a0)
      simp only [mu_translatedFields,sub_add_cancel]
    change C'.radius/2 * ((Internal.boundaryTrace C' F'.phi C'.a0-c)^2 -
        Real.log (1-Internal.boundaryTrace C' (mu F') C'.a0)) =
      C.radius/2 * ((Internal.boundaryTrace C F.phi C.a0-c)^2 -
        Real.log (1-Internal.boundaryTrace C (mu F) C.a0))
    rw [hMuTrace]
    dsimp only [Internal.boundaryTrace,F',C',translatedFields,translatedField,translatedCylinder]
    simp only [sub_add_cancel]
  have hDurationTranslation :
      Internal.boundaryDuration F' C' C'.a0 C'.a1 =
        Internal.boundaryDuration F C C.a0 C.a1 :=
    boundaryDuration_translatedCylinder a F C hC.1.le
  have hObservationTranslation :
      Internal.boundaryObservation F' C' c C'.a0 C'.a1 =
        Internal.boundaryObservation F C c C.a0 C.a1 :=
    boundaryObservation_translatedCylinder a F C c hC.1.le
  have hDuration' :
      Internal.boundaryDuration F' C' C'.a0 C'.a1 = Cobs*C'.radius := by
    calc
      Internal.boundaryDuration F' C' C'.a0 C'.a1 =
          Internal.boundaryDuration F C C.a0 C.a1 := hDurationTranslation
      _ = Cobs*C.radius := hDuration
      _ = Cobs*C'.radius := by rfl

  let m₀' : ℝ := Internal.boundaryTrace C' F'.m C'.a0
  let E₀' : ℝ := Internal.shiftedBoundaryEnergy F' C' c C'.a0
  let X : ℝ := C'.radius*(Internal.boundaryTrace C' F'.phi C'.a0-c)^2
  have hInitialBounds :=
    source_radiusCylinder_initial_shifted_energy_bounds hSource' hC' hGeometry' hκ hK c
  change 0 ≤ m₀' ∧ 0 ≤ E₀' ∧ E₀' ≤ X/2+m₀'/κ ∧
    X = (radiusCylinderChartShiftedBoundary F' C' c 0)^2/C'.radius ∧
      (X ≤ m₀' → E₀' ≤ D₀*m₀') ∧ (m₀' < X → E₀' ≤ D₀*X) at hInitialBounds
  rcases hInitialBounds with
    ⟨hm₀',hE₀',_,_,hEnergyMass,hEnergyScalar⟩
  have hEnergyOriginal : E₀' = E₀ := hEnergyTranslation

  by_cases hMassBranch : X ≤ m₀'
  · have hEnergyMass' : E₀' ≤ D₀*m₀' := hEnergyMass hMassBranch
    by_cases hEnergyZero : E₀' = 0
    · change δE*E₀ ≤ Internal.boundaryObservation F C c C.a0 C.a1
      rw [← hEnergyOriginal,hEnergyZero]
      simpa only [mul_zero] using hObservationNonneg
    · have hEnergyPos : 0 < E₀' := lt_of_le_of_ne hE₀' (Ne.symm hEnergyZero)
      have hMassPos : 0 < m₀' := by
        by_contra hNot
        have hMassNonpos : m₀' ≤ 0 := le_of_not_gt hNot
        have hProductNonpos : D₀*m₀' ≤ 0 := by
          simpa only [mul_comm] using
            (mul_nonpos_of_nonpos_of_nonneg hMassNonpos hD₀.le)
        nlinarith only [hEnergyPos,hEnergyMass',hProductNonpos]
      have hPrefixDurationPos : 0 < C₀*C'.radius := mul_pos hC₀ hC'.2.1
      have hPrefixDurationFits : C₀*C'.radius ≤
          Internal.boundaryDuration F' C' C'.a0 C'.a1 := by
        calc
          C₀*C'.radius ≤ Cobs*C'.radius :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hC'.2.1.le
          _ = Internal.boundaryDuration F' C' C'.a0 C'.a1 := hDuration'.symm
      obtain ⟨Cprefix,hPrefixStart,hPrefixRadius,hPrefixBoundary,hPrefixEnd,
        hPrefixC,hPrefixGeometry,hPrefixDuration,hPrefixMass,hPrefixObservation⟩ :=
        source_radiusCylinder_duration_prefix hSource' hC' hGeometry'
          hPrefixDurationPos hPrefixDurationFits
      have hPrefixMassPos :
          0 < Internal.boundaryTrace Cprefix F'.m Cprefix.a0 := by
        rw [hPrefixMass]
        exact hMassPos
      have hPrefixExactDuration :
          Internal.boundaryDuration F' Cprefix Cprefix.a0 Cprefix.a1 =
            C₀*Cprefix.radius := by
        calc
          Internal.boundaryDuration F' Cprefix Cprefix.a0 Cprefix.a1 = C₀*C'.radius :=
            hPrefixDuration
          _ = C₀*Cprefix.radius := by rw [hPrefixRadius]
      have hSmallObservation := hMassObservation (originalTriangle (D.initial-D.endpoint))
        F' Cprefix hSource' hPrefixC hPrefixGeometry hPrefixMassPos hPrefixExactDuration c
      have hδED₀ : δE*D₀ ≤ δm := by
        have h := (le_div_iff₀ hD₀).mp hδEMass
        nlinarith only [h]
      have hScaledEnergy : δE*E₀ ≤ δm*m₀' := by
        calc
          δE*E₀ = δE*E₀' := by rw [hEnergyOriginal]
          _ ≤ δE*(D₀*m₀') := mul_le_mul_of_nonneg_left hEnergyMass' hδEPos.le
          _ = (δE*D₀)*m₀' := by ring
          _ ≤ δm*m₀' := mul_le_mul_of_nonneg_right hδED₀ hm₀'
      have hSmallObservationFull : δm*m₀' <
          Internal.boundaryObservation F C c C.a0 C.a1 := by
        calc
          δm*m₀' = δm*Internal.boundaryTrace Cprefix F'.m Cprefix.a0 := by
            rw [hPrefixMass]
          _ < Internal.boundaryObservation F' Cprefix c Cprefix.a0 Cprefix.a1 :=
            hSmallObservation
          _ ≤ Internal.boundaryObservation F' C' c C'.a0 C'.a1 := hPrefixObservation c
          _ = Internal.boundaryObservation F C c C.a0 C.a1 := hObservationTranslation
      exact le_trans hScaledEnergy (le_of_lt hSmallObservationFull)
  · have hEnergyScalar' : E₀' ≤ D₀*X :=
      hEnergyScalar (lt_of_not_ge hMassBranch)
    have hLongScalar : K*C'.radius ≤
        Internal.boundaryDuration F' C' C'.a0 C'.a1 := by
      calc
        K*C'.radius ≤ Cobs*C'.radius :=
          mul_le_mul_of_nonneg_right (by
            dsimp [Cobs]
            exact le_trans (by linarith : K ≤ K+4) (le_max_right _ _)) hC'.2.1.le
        _ = Internal.boundaryDuration F' C' C'.a0 C'.a1 := hDuration'.symm
    have hScalarObservation' := hScalarBranch hSource' hC' hGeometry' c
      hLongScalar (lt_of_not_ge hMassBranch)
    have hScaledEnergy : δE*E₀ ≤ δs*E₀' := by
      calc
        δE*E₀ = δE*E₀' := by rw [hEnergyOriginal]
        _ ≤ δs*E₀' := mul_le_mul_of_nonneg_right hδEScalar hE₀'
    exact le_trans hScaledEnergy (le_of_lt (by
      calc
        δs*E₀' < Internal.boundaryObservation F' C' c C'.a0 C'.a1 := hScalarObservation'
        _ = Internal.boundaryObservation F C c C.a0 C.a1 := hObservationTranslation))

end ExtensionPrinciple.Proofs
