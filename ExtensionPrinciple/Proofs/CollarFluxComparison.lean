import ExtensionPrinciple.Proofs.CollarScalarEnergy
import ExtensionPrinciple.Proofs.CollarInverseLapseComparison

/-! Internal pointwise incoming-ray flux comparison, latest TeX 1013–1019.
Consumes the proved annular scalar and inverse-lapse estimates. The local
collar gap is supplied by the later stopped-ray consumer, never by a root. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The source scalar-square inequality and annular energy bound control
incoming-ray mass loss using boundary outgoing flux and actual mass deficit. -/
theorem source_radiusCylinder_collar_flux_bound
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    {p : Point} (hp : p ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hGap : 2*(Internal.boundaryTrace C F.m C.a0 +
        radiusCylinderIncomingFluxTotal F C) < F.r p.1 p.2) :
    (1-mu F p.1 p.2)*
        (F.zeta p.1 p.2/(-F.nu p.1 (C.boundary p.1)))^2 /
        (2*((-F.nu p.1 p.2)/(-F.nu p.1 (C.boundary p.1)))) ≤
      ((1-mu F p.1 (C.boundary p.1))/
        (1-2*(Internal.boundaryTrace C F.m C.a0+
          radiusCylinderIncomingFluxTotal F C)/F.r p.1 p.2))*
        (F.zeta p.1 (C.boundary p.1)/(-F.nu p.1 (C.boundary p.1)))^2 +
      (2*((F.r p.1 p.2)⁻¹-C.radius⁻¹)/
        (1-2*(Internal.boundaryTrace C F.m C.a0+
          radiusCylinderIncomingFluxTotal F C)/F.r p.1 p.2))*
        (F.m p.1 (C.boundary p.1)-F.m p.1 p.2) := by
  rcases p with ⟨u,v⟩
  let M := Internal.boundaryTrace C F.m C.a0+radiusCylinderIncomingFluxTotal F C
  have hMass := source_radiusCylinder_interiorMass_collar_bound hSource hC hp
  have hM : 0 ≤ M := hMass.1.trans hMass.2
  have hGapM : 2*M < F.r u v := hGap
  have hr : 0 < F.r u v := by nlinarith only [hM,hGapM]
  have hCoords := (originalTriangle_mem_iff ui (u,v)).mp hp.1
  have huv : u < v := by
    by_contra h
    have heq : u=v := le_antisymm hCoords.2.1 (le_of_not_gt h)
    have hAxisPoint : (u,u) ∈ (originalTriangle ui).points := by
      simpa only [← heq] using hp.1
    have hAxis := (hSource.2.1.2.2.2.1 u hAxisPoint).1
    have hZero : F.r u v=0 := by simpa only [← heq] using hAxis
    exact (ne_of_gt hr) hZero
  have hpOff : (u,v) ∈ (originalTriangle ui).offAxis := ⟨hp.1,huv⟩
  have hBoundary := hC.2.2 u hp.2.1
  have hSignsB := hSource.2.2.1 (u,C.boundary u) hBoundary.1.1
  let d : ℝ := 1-2*M/F.r u v
  let rho : ℝ := (-F.nu u v)/(-F.nu u (C.boundary u))
  let mb : ℝ := 1-mu F u (C.boundary u)
  let x : ℝ := F.zeta u v/(-F.nu u (C.boundary u))
  let y : ℝ := F.zeta u (C.boundary u)/(-F.nu u (C.boundary u))
  let D : ℝ := F.m u (C.boundary u)-F.m u v
  let dr : ℝ := (F.r u v)⁻¹-C.radius⁻¹
  have hd : 0 < d := sub_pos.mpr ((div_lt_one hr).mpr hGap)
  have hmb : 0 < mb := sub_pos.mpr hSignsB.2.2.2
  have hInverse : (1-mu F u v)/rho ≤ mb/d :=
    source_radiusCylinder_inverseLapse_margin_bound hSource hC hp hGap
  have hEnergy : (y-x)^2 ≤ (2*D/mb)*dr :=
    source_radiusCylinder_scalar_difference_sq_bound hSource hC hp hpOff
  have hSquare : x^2 ≤ 2*y^2+2*(y-x)^2 := by
    nlinarith only [sq_nonneg (x-2*y)]
  have hCoeff : (1-mu F u v)/(2*rho) ≤ mb/(2*d) := by
    have h := div_le_div_of_nonneg_right hInverse (by norm_num : (0:ℝ) ≤ 2)
    convert h using 1 <;> ring
  have hCoeffB : 0 ≤ mb/(2*d) := div_nonneg hmb.le (mul_nonneg (by norm_num) hd.le)
  have hSqEnergy : x^2 ≤ 2*y^2+2*((2*D/mb)*dr) :=
    hSquare.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hEnergy (by norm_num : (0:ℝ) ≤ 2)))
  change (1-mu F u v)*x^2/(2*rho) ≤ (mb/d)*y^2+(2*dr/d)*D
  calc
    _ = ((1-mu F u v)/(2*rho))*x^2 := by ring
    _ ≤ (mb/(2*d))*x^2 := mul_le_mul_of_nonneg_right hCoeff (sq_nonneg x)
    _ ≤ (mb/(2*d))*(2*y^2+2*((2*D/mb)*dr)) :=
      mul_le_mul_of_nonneg_left hSqEnergy hCoeffB
    _ = _ := by
      field_simp [ne_of_gt hmb,ne_of_gt hd]

end ExtensionPrinciple.Proofs
