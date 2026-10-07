import ExtensionPrinciple.Proofs.BoundaryScalarDerivative
import ExtensionPrinciple.Proofs.CoordinateDerivativeTransport
import ExtensionPrinciple.Proofs.CylinderCoordinateInverseCalculus
import ExtensionPrinciple.Proofs.ShiftedScalarCalculus

/-! Actual radial and normalized tangential derivatives of the boundary
observation, sourceTeX801–850. No boundary derivative is postulated. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The shifted trace expressed in the actual outer normalized time. -/
def radiusCylinderChartShiftedBoundary (F : NullFields) (C : Internal.RadiusCylinder)
    (c s : ℝ) : ℝ :=
  Internal.boundaryTrace C (Internal.shiftedScalar F c) (radiusCylinderOutgoingTimeInverse F C s)

/-- The source radial derivative of psi is A-c at actual off-axis points. -/
theorem source_radial_shiftedScalar_identity {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) (c : ℝ) {p : Point}
    (hp : p ∈ D.offAxis) :
    radialDerivative D F (Internal.shiftedScalar F c) p.1 p.2 = alphaRatio F p.1 p.2 - c := by
  have hV := shiftedScalar_vLaw_on_domain hSource c hp.1
  have hChosen := hV.derivWithin ((offAxis_vSlice_uniqueDiffOn hp).uniqueDiffWithinAt hp.1)
  dsimp [radialDerivative]
  rw [hChosen]
  dsimp [alphaRatio,alpha]
  field_simp [ne_of_gt (hSource.2.2.1 p hp.1).1] <;> ring

/-- The actual normalized-time derivative is zeta/(-nu)+T on the boundary,
precisely the tangential term used by the normalized observation density. -/
theorem radiusCylinder_chartShiftedBoundary_hasDerivWithinAt {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C)
    (c : ℝ) {s : ℝ} (hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) :
    HasDerivWithinAt (radiusCylinderChartShiftedBoundary F C c)
      (F.zeta (radiusCylinderOutgoingTimeInverse F C s)
          (C.boundary (radiusCylinderOutgoingTimeInverse F C s)) /
        (-F.nu (radiusCylinderOutgoingTimeInverse F C s)
          (C.boundary (radiusCylinderOutgoingTimeInverse F C s))) +
        scalarRatio F (radiusCylinderOutgoingTimeInverse F C s)
          (C.boundary (radiusCylinderOutgoingTimeInverse F C s)))
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) s := by
  have hTime := radiusCylinder_boundaryTime_calculus hSource hC
  have hNorm := radiusCylinder_chart_boundary_normalization hSource hC
  have hd := (radiusCylinder_boundaryDensity_contDiffOn hSource hC).continuousOn
  have hNonzero : ∀ u ∈ Set.Icc C.a0 C.a1, -F.nu u (C.boundary u) ≠ 0 := by
    intro u hu
    exact neg_ne_zero.mpr (hSource.2.2.1 _ (hC.2.2 u hu).1.1).2.1.ne
  have hG : ∀ u ∈ Set.Icc C.a0 C.a1,
      HasDerivWithinAt (Internal.boundaryTrace C (Internal.shiftedScalar F c))
        (F.zeta u (C.boundary u)-F.nu u (C.boundary u)*scalarRatio F u (C.boundary u))
        (Set.Icc C.a0 C.a1) u :=
    fun u hu => radiusCylinder_boundaryShiftedScalar_hasDerivWithinAt hSource hC c hu
  have hsBase : s ∈ Set.Icc (radiusCylinderBoundaryTime F C C.a0)
      (radiusCylinderBoundaryTime F C C.a1) := by rw [hNorm.1]; exact hs
  have h := coordinate_inverse_derivative_transport hC.1 hTime.2.1.continuousOn
    hTime.2.2 hTime.1 hd hNonzero hG hsBase
  rw [hNorm.1] at h
  let u := radiusCylinderOutgoingTimeInverse F C s
  have hu : u ∈ Set.Icc C.a0 C.a1 :=
    (radiusCylinder_coordinate_inverse_properties hSource hC).2.1.2.1 s hs
  have hCoeff : (F.zeta u (C.boundary u)-F.nu u (C.boundary u)*scalarRatio F u (C.boundary u)) /
      (-F.nu u (C.boundary u)) = F.zeta u (C.boundary u) / (-F.nu u (C.boundary u)) +
      scalarRatio F u (C.boundary u) := by
    have hNuNe : F.nu u (C.boundary u) ≠ 0 := neg_ne_zero.mp (hNonzero u hu)
    field_simp [hNuNe] <;> ring
  change HasDerivWithinAt (radiusCylinderChartShiftedBoundary F C c) _ _ _ at h
  exact h.congr_deriv hCoeff

end ExtensionPrinciple.Proofs
