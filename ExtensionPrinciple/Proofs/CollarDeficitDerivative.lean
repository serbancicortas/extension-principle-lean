import ExtensionPrinciple.Proofs.CollarFluxComparison
import ExtensionPrinciple.Proofs.CollarFluxBounds
import ExtensionPrinciple.Proofs.JointMassCalculus

/-! Internal original-u annular-deficit differential inequality, latest
TeX 1020–1026. The fixed incoming label is on the certified actual source.
No estimate is a premise: the pointwise collar flux bound is consumed as a proof. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

/-- Differentiate the actual annular mass deficit and derive the source
inequality in original-u time, with boundary lapse supplying dτ/du. -/
theorem source_radiusCylinder_deficit_derivative_bound
    {ui u vstar : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hu : u ∈ Set.Ioo C.a0 C.a1)
    (hp : (u,vstar) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hpOff : (u,vstar) ∈ (originalTriangle ui).offAxis)
    (hGap : 2*(Internal.boundaryTrace C F.m C.a0+
        radiusCylinderIncomingFluxTotal F C) < F.r u vstar) :
    HasDerivAt (fun w => Internal.boundaryTrace C F.m w-F.m w vstar)
      (radiusCylinderIncomingFluxDensity F C u-
        radiusCylinderOutgoingFluxDensity F C u-massGradientU F (u,vstar)) u ∧
    radiusCylinderIncomingFluxDensity F C u-
        radiusCylinderOutgoingFluxDensity F C u-massGradientU F (u,vstar) ≤
      radiusCylinderIncomingFluxDensity F C u+
        (2/(1-2*(Internal.boundaryTrace C F.m C.a0+
          radiusCylinderIncomingFluxTotal F C)/F.r u vstar)-1)*
          radiusCylinderOutgoingFluxDensity F C u+
        (-Internal.boundaryTrace C F.nu u)*
          (2*((F.r u vstar)⁻¹-C.radius⁻¹)/
            (1-2*(Internal.boundaryTrace C F.m C.a0+
              radiusCylinderIncomingFluxTotal F C)/F.r u vstar))*
          (Internal.boundaryTrace C F.m u-F.m u vstar) := by
  have huC : u ∈ Set.Icc C.a0 C.a1 := ⟨hu.1.le,hu.2.le⟩
  have hBoundary := hC.2.2 u huC
  have hSignsB := hSource.2.2.1 (u,C.boundary u) hBoundary.1.1
  have hSigns := hSource.2.2.1 (u,vstar) hpOff.1
  have hInitial := hC.2.2 C.a0 ⟨le_rfl,hC.1.le⟩
  have hui0 := ((originalTriangle_offAxis_mem_iff ui
    (C.a0,C.boundary C.a0)).mp hInitial.1).1
  have hui : ui < u := hui0.trans_lt hu.1
  have hCoords := (originalTriangle_offAxis_mem_iff ui (u,vstar)).mp hpOff
  have hSliceNhds : (originalTriangle ui).uSlice vstar ∈ 𝓝 u := by
    refine Filter.mem_of_superset (Ioo_mem_nhds hui hCoords.2.1) ?_
    intro w hw
    exact (originalTriangle_mem_iff ui (w,vstar)).mpr
      ⟨hw.1.le,hw.2.le,hw.2.trans_le hCoords.2.2,hCoords.2.2⟩
  have hMassU : HasDerivAt (fun w => F.m w vstar) (massGradientU F (u,vstar)) u := by
    rcases hSource.2.2.2 with ⟨_,_,_,_,_,_,hLaw,_,_,_⟩
    exact (hLaw (u,vstar) hpOff).hasDerivAt hSliceNhds
  have hBoundaryMass := radiusCylinder_boundaryMass_hasDerivWithinAt hSource hC huC
  have hFluxIdentity :
      (1-mu F u (C.boundary u))/2*
        ((F.zeta u (C.boundary u))^2/F.nu u (C.boundary u)-
          F.nu u (C.boundary u)*(scalarRatio F u (C.boundary u))^2) =
      radiusCylinderIncomingFluxDensity F C u-radiusCylinderOutgoingFluxDensity F C u := by
    dsimp [radiusCylinderIncomingFluxDensity,radiusCylinderOutgoingFluxDensity,
      Internal.boundaryTrace]
    field_simp [ne_of_lt hSignsB.2.1]
    ring
  have hBoundaryAt := (hBoundaryMass.congr_deriv hFluxIdentity).hasDerivAt
    (Icc_mem_nhds hu.1 hu.2)
  constructor
  · exact hBoundaryAt.sub hMassU
  · have hFlux := source_radiusCylinder_collar_flux_bound hSource hC hp hGap
    have hRadiusPos := hSource.2.1.2.2.2.2 (u,vstar) hpOff
    have hDpos : 0 < 1-2*(Internal.boundaryTrace C F.m C.a0+
        radiusCylinderIncomingFluxTotal F C)/F.r u vstar :=
      sub_pos.mpr ((div_lt_one hRadiusPos).mpr hGap)
    have hRhoB : 0 < -F.nu u (C.boundary u) := neg_pos.mpr hSignsB.2.1
    have hScaled := mul_le_mul_of_nonneg_left hFlux hRhoB.le
    have hConversion :
        -massGradientU F (u,vstar) ≤
          (2/(1-2*(Internal.boundaryTrace C F.m C.a0+
            radiusCylinderIncomingFluxTotal F C)/F.r u vstar))*
            radiusCylinderOutgoingFluxDensity F C u+
          (-Internal.boundaryTrace C F.nu u)*
            (2*((F.r u vstar)⁻¹-C.radius⁻¹)/
              (1-2*(Internal.boundaryTrace C F.m C.a0+
                radiusCylinderIncomingFluxTotal F C)/F.r u vstar))*
            (Internal.boundaryTrace C F.m u-F.m u vstar) := by
      convert hScaled using 1 <;>
        dsimp [massGradientU,radiusCylinderOutgoingFluxDensity,Internal.boundaryTrace] <;>
        field_simp [ne_of_lt hSigns.2.1,ne_of_lt hSignsB.2.1,ne_of_gt hDpos,ne_of_gt hRadiusPos] <;> ring
    linarith only [hConversion]

end ExtensionPrinciple.Proofs
