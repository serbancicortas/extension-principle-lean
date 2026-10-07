import ExtensionPrinciple.Proofs.CoordinateSubintervalTransport
import ExtensionPrinciple.Proofs.CylinderCoordinateInverse
import ExtensionPrinciple.Proofs.BoundaryObservationContinuity

/-! Boundary duration and observation on a contained boundary, in the single
outer normalized chart. Source TeX801–850. All densities are literal source
expressions; continuity and substitution are internal consequences. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Smaller-boundary proper-time density with respect to the fixed outer time. -/
def nestedBoundaryDurationDensity (F : NullFields) (C C' : Internal.RadiusCylinder)
    (s : ℝ) : ℝ :=
  let u := radiusCylinderOutgoingTimeInverse F C s
  (-F.nu u (C'.boundary u)) / (-F.nu u (C.boundary u))

/-- Smaller-boundary observation density with respect to the same outer time. -/
def nestedBoundaryObservationDensity (F : NullFields) (C C' : Internal.RadiusCylinder)
    (c s : ℝ) : ℝ :=
  let u := radiusCylinderOutgoingTimeInverse F C s
  sourceBoundaryObservationDensity F C' c u / (-F.nu u (C.boundary u))

/-- Both invariant boundary integrals use the restriction of one outer chart.
No continuity outside the actual smaller-boundary interval is required. -/
theorem radiusCylinder_nestedBoundary_integrals {D : TriangleDomain} {F : NullFields}
    {C C' : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hC' : Internal.IsRadiusCylinder D F C')
    (hStart : C.a0 ≤ C'.a0) (hEnd : C'.a1 ≤ C.a1)
    (c : ℝ) {a b : ℝ} (ha : a ∈ Set.Icc C'.a0 C'.a1)
    (hb : b ∈ Set.Icc C'.a0 C'.a1) (hab : a ≤ b) :
    (∫ s in radiusCylinderBoundaryTime F C a..radiusCylinderBoundaryTime F C b,
      nestedBoundaryDurationDensity F C C' s) = Internal.boundaryDuration F C' a b ∧
    (∫ s in radiusCylinderBoundaryTime F C a..radiusCylinderBoundaryTime F C b,
      nestedBoundaryObservationDensity F C C' c s) =
      Internal.boundaryObservation F C' c a b := by
  have hTime := radiusCylinder_boundaryTime_calculus hSource hC
  have haOuter : a ∈ Set.Icc C.a0 C.a1 := ⟨hStart.trans ha.1, ha.2.trans hEnd⟩
  have hbOuter : b ∈ Set.Icc C.a0 C.a1 := ⟨hStart.trans hb.1, hb.2.trans hEnd⟩
  have hSub : Set.Icc a b ⊆ Set.Icc C'.a0 C'.a1 := by
    intro u hu
    exact ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
  have hd := (radiusCylinder_boundaryDensity_contDiffOn hSource hC).continuousOn
  have hNe : ∀ u ∈ Set.Icc C.a0 C.a1, -F.nu u (C.boundary u) ≠ 0 := by
    intro u hu
    exact neg_ne_zero.mpr (hSource.2.2.1 _ (hC.2.2 u hu).1.1).2.1.ne
  have hDurationContinuous :=
    (radiusCylinder_boundaryDensity_contDiffOn hSource hC').continuousOn.mono hSub
  have hObservationContinuous :=
    (radiusCylinder_observationDensity_continuousOn hSource hC' c).mono hSub
  have hDuration := coordinate_globalInverse_subinterval_integral hC.1 haOuter hbOuter hab
    hTime.2.1.continuousOn hTime.2.2 hd hTime.1 hNe hDurationContinuous
  have hObservation := coordinate_globalInverse_subinterval_integral hC.1 haOuter hbOuter hab
    hTime.2.1.continuousOn hTime.2.2 hd hTime.1 hNe hObservationContinuous
  constructor
  · change _ = ∫ u in Set.Icc a b, -Internal.boundaryTrace C' F.nu u
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    exact hDuration
  · change _ = ∫ u in Set.Icc a b, sourceBoundaryObservationDensity F C' c u
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    exact hObservation

end ExtensionPrinciple.Proofs
