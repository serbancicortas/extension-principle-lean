import ExtensionPrinciple.Proofs.BoundaryObservationContinuity
import ExtensionPrinciple.Proofs.BoundaryTimeDuration
import ExtensionPrinciple.Proofs.BoundaryTimeLevel
import ExtensionPrinciple.Proofs.CylinderExistence
import ExtensionPrinciple.Internal.BoundaryEnergy
import ExtensionPrinciple.Internal.CylinderChart

/-! Prefix a source radius cylinder at a prescribed positive amount of its
boundary duration. The boundary curve is unchanged. Source: latest TeX
801–818, 1497–1503, 1540–1543. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- A positive initial duration is realized by an actual prefix cylinder.
Its geometry and observation are inherited from the original cylinder. -/
theorem source_radiusCylinder_duration_prefix
    {ui κ K d : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hd : 0 < d)
    (hduration : d ≤ Internal.boundaryDuration F C C.a0 C.a1) :
    ∃ C' : Internal.RadiusCylinder,
      C'.a0 = C.a0 ∧ C'.radius = C.radius ∧ C'.boundary = C.boundary ∧
        C'.a1 ≤ C.a1 ∧
        Internal.IsRadiusCylinder (originalTriangle ui) F C' ∧
        Internal.CylinderGeometry (originalTriangle ui) F C' κ K ∧
        Internal.boundaryDuration F C' C'.a0 C'.a1 = d ∧
        Internal.boundaryTrace C' F.m C'.a0 =
          Internal.boundaryTrace C F.m C.a0 ∧
        ∀ c : ℝ,
          Internal.boundaryObservation F C' c C'.a0 C'.a1 ≤
            Internal.boundaryObservation F C c C.a0 C.a1 := by
  let τ := radiusCylinderBoundaryTime F C
  let q := τ C.a0 + d
  have hWholeDuration := radiusCylinder_boundaryDuration_eq_time_difference
    hSource hC ⟨le_rfl,hC.1.le⟩ ⟨hC.1.le,le_rfl⟩ hC.1.le
  have hqLower : τ C.a0 ≤ q := by
    dsimp [q]
    linarith
  have hqUpper : q ≤ τ C.a1 := by
    dsimp [q]
    rw [hWholeDuration] at hduration
    linarith
  obtain ⟨a1', ⟨ha1'Bounds,hLevel⟩, _hUnique⟩ :=
    radiusCylinder_boundaryTime_level_existsUnique hSource hC
      ⟨le_rfl,hC.1.le⟩ ⟨hC.1.le,le_rfl⟩ hC.1.le hqLower hqUpper
  have ha1'Strict : C.a0 < a1' := by
    by_contra hNot
    have hLe : a1' ≤ C.a0 := le_of_not_gt hNot
    have hEq : a1' = C.a0 := le_antisymm hLe ha1'Bounds.1
    rw [hEq] at hLevel
    dsimp [q] at hLevel
    linarith
  let C' : Internal.RadiusCylinder := ⟨C.a0,a1',C.radius,C.boundary⟩
  have hC' : Internal.IsRadiusCylinder (originalTriangle ui) F C' := by
    refine ⟨ha1'Strict,hC.2.1,?_⟩
    intro u hu
    have huOuter : u ∈ Set.Icc C.a0 C.a1 :=
      ⟨hu.1,hu.2.trans ha1'Bounds.2⟩
    exact hC.2.2 u huOuter
  have hGeometry' : Internal.CylinderGeometry (originalTriangle ui) F C' κ K := by
    constructor
    · intro p hp
      change p ∈ Internal.cylinderPoints (originalTriangle ui) F C' at hp
      have hpOuter : p ∈ Internal.cylinderPoints (originalTriangle ui) F C :=
        ⟨hp.1,⟨hp.2.1.1,hp.2.1.2.trans ha1'Bounds.2⟩,hp.2.2⟩
      exact hGeometry.1 p hpOuter
    · intro C'' hC'' hStart hEnd hRadius
      exact hGeometry.2 C'' hC'' hStart (hEnd.trans ha1'Bounds.2) hRadius

  have hPrefixDurationFormula :
      Internal.boundaryDuration F C' C'.a0 C'.a1 =
        radiusCylinderBoundaryTime F C' C'.a1 - radiusCylinderBoundaryTime F C' C'.a0 :=
    radiusCylinder_boundaryDuration_eq_time_difference hSource hC'
      ⟨le_rfl,ha1'Strict.le⟩ ⟨ha1'Strict.le,le_rfl⟩ ha1'Strict.le
  have hTimeSame : ∀ x, radiusCylinderBoundaryTime F C' x = τ x := by
    intro x
    rfl
  have hPrefixDuration : Internal.boundaryDuration F C' C'.a0 C'.a1 = d := by
    calc
      Internal.boundaryDuration F C' C'.a0 C'.a1 =
          radiusCylinderBoundaryTime F C' C'.a1 - radiusCylinderBoundaryTime F C' C'.a0 :=
        hPrefixDurationFormula
      _ = τ a1' - τ C.a0 := by
        rw [hTimeSame C'.a1, hTimeSame C'.a0]
      _ = d := by
        change τ a1' = τ C.a0 + d at hLevel
        linarith only [hLevel]

  refine ⟨C',rfl,rfl,rfl,ha1'Bounds.2,hC',hGeometry',hPrefixDuration,rfl,?_⟩
  intro c
  have hDensityContinuous := radiusCylinder_observationDensity_continuousOn
    hSource hC c
  have hDensityIntegrable :
      IntegrableOn (sourceBoundaryObservationDensity F C c)
        (Set.Icc C.a0 C.a1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hC.1.le).1
      (hDensityContinuous.intervalIntegrable_of_Icc hC.1.le)
  have hDensityNonneg :
      ∀ u ∈ Set.Icc C.a0 C.a1, 0 ≤ sourceBoundaryObservationDensity F C c u := by
    intro u hu
    have hFace := hC.2.2 u hu
    have hNuNeg := (hSource.2.2.1 (u,C.boundary u) hFace.1.1).2.1
    dsimp [sourceBoundaryObservationDensity]
    exact add_nonneg
      (mul_nonneg (le_of_lt (neg_pos.mpr hNuNeg)) (sq_nonneg _))
      (div_nonneg (sq_nonneg _) (le_of_lt (neg_pos.mpr hNuNeg)))
  have hDensityNonnegAE :
      0 ≤ᵐ[volume.restrict (Set.Icc C.a0 C.a1)]
        sourceBoundaryObservationDensity F C c := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact hDensityNonneg u hu
  have hIccSubset : Set.Icc C.a0 a1' ⊆ Set.Icc C.a0 C.a1 :=
    Set.Icc_subset_Icc le_rfl ha1'Bounds.2
  have hObservationIntegralMonotone :=
    MeasureTheory.setIntegral_mono_set hDensityIntegrable
      hDensityNonnegAE hIccSubset.eventuallySubset
  have hPrefixObservation :
      Internal.boundaryObservation F C' c C'.a0 C'.a1 =
        ∫ u in Set.Icc C.a0 a1', sourceBoundaryObservationDensity F C c u := by
    simp only [Internal.boundaryObservation, sourceBoundaryObservationDensity,
      Internal.boundaryTrace, C']
  have hOuterObservation :
      Internal.boundaryObservation F C c C.a0 C.a1 =
        ∫ u in Set.Icc C.a0 C.a1, sourceBoundaryObservationDensity F C c u := by
    rfl
  calc
    Internal.boundaryObservation F C' c C'.a0 C'.a1 =
        ∫ u in Set.Icc C.a0 a1', sourceBoundaryObservationDensity F C c u :=
          hPrefixObservation
    _ ≤ ∫ u in Set.Icc C.a0 C.a1, sourceBoundaryObservationDensity F C c u :=
          hObservationIntegralMonotone
    _ = Internal.boundaryObservation F C c C.a0 C.a1 := hOuterObservation.symm

end ExtensionPrinciple.Proofs
