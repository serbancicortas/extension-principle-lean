import ExtensionPrinciple.Proofs.BoundaryObservationContinuity
import ExtensionPrinciple.Proofs.CoordinateInverseIntegralTransport
import ExtensionPrinciple.Proofs.CylinderCoordinateInverse

/-! The actual source boundary observation in the single normalized chart,
sourceTeX801–850. Density regularity and substitution are proved internally. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Normalized outer-boundary observation density, using the actual inverse
label and the source scalar/radial ratios. -/
def radiusCylinderChartObservationDensity (F : NullFields) (C : Internal.RadiusCylinder)
    (c s : ℝ) : ℝ :=
  let u := radiusCylinderOutgoingTimeInverse F C s
  (alphaRatio F u (C.boundary u) - c)^2 +
    (F.zeta u (C.boundary u) / (-F.nu u (C.boundary u)) +
      scalarRatio F u (C.boundary u))^2

private theorem observation_density_rescaling (N Z T A : ℝ) (hN : N ≠ 0) :
    (N*A^2 + (Z+N*T)^2/N)/N = A^2 + (Z/N+T)^2 := by
  field_simp [hN]

/-- The original boundary integral equals the normalized-time observation
integral on the exact chart interval. No observation estimate is assumed. -/
theorem radiusCylinder_boundaryObservation_chart {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C)
    (c : ℝ) :
    (∫ s in 0..radiusCylinderBoundaryTime F C C.a1,
      radiusCylinderChartObservationDensity F C c s) =
      Internal.boundaryObservation F C c C.a0 C.a1 := by
  let d := fun u => -F.nu u (C.boundary u)
  let w := sourceBoundaryObservationDensity F C c
  have hTime := radiusCylinder_boundaryTime_calculus hSource hC
  have hNorm := radiusCylinder_chart_boundary_normalization hSource hC
  have hd := (radiusCylinder_boundaryDensity_contDiffOn hSource hC).continuousOn
  have hNNe : ∀ u ∈ Set.Icc C.a0 C.a1, d u ≠ 0 := by
    intro u hu
    exact neg_ne_zero.mpr (hSource.2.2.1 _ (hC.2.2 u hu).1.1).2.1.ne
  have hSub := coordinate_inverse_integral_transport hC.1 hTime.2.1.continuousOn
    hTime.2.2 hd hTime.1 hNNe (radiusCylinder_observationDensity_continuousOn hSource hC c)
  rw [hNorm.1] at hSub
  have hMap := (radiusCylinder_coordinate_inverse_properties hSource hC).2.1.2.1
  have hEq : (∫ s in 0..radiusCylinderBoundaryTime F C C.a1,
      radiusCylinderChartObservationDensity F C c s) =
      ∫ s in 0..radiusCylinderBoundaryTime F C C.a1,
        w (radiusCylinderOutgoingTimeInverse F C s) / d (radiusCylinderOutgoingTimeInverse F C s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
      simpa only [Set.uIcc_of_le hNorm.2.1.le] using hs
    let u := radiusCylinderOutgoingTimeInverse F C s
    have hAlgebra := observation_density_rescaling (d u) (F.zeta u (C.boundary u))
      (scalarRatio F u (C.boundary u)) (alphaRatio F u (C.boundary u)-c) (hNNe u (hMap s hs'))
    dsimp [radiusCylinderChartObservationDensity,w,sourceBoundaryObservationDensity,Internal.boundaryTrace,d,u] at hAlgebra ⊢
    simpa only [sub_eq_add_neg,neg_mul] using hAlgebra.symm
  have hOld : (∫ u in C.a0..C.a1, w u) = Internal.boundaryObservation F C c C.a0 C.a1 := by
    change _ = (∫ u in Set.Icc C.a0 C.a1,w u)
    rw [integral_Icc_eq_integral_Ioc]
    exact intervalIntegral.integral_of_le hC.1.le
  exact hEq.trans (hSub.trans hOld)

end ExtensionPrinciple.Proofs
