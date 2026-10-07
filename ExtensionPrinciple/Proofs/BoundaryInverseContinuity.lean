import ExtensionPrinciple.Proofs.BoundaryLabelInverse
import ExtensionPrinciple.Proofs.BoundaryTime
import Mathlib.Topology.Homeomorph.Lemmas

/-! P07 certified entry inverse continuity, sole source TeX824–850.
Compactness and the actual monotone boundary bijection supply continuity. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The inverse label is continuous on the certified closed entry interval. -/
theorem radiusCylinder_boundaryInverse_continuousOn {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C) :
    ContinuousOn (radiusCylinderBoundaryInverse C)
      (Set.Icc (C.boundary C.a0) (C.boundary C.a1)) := by
  obtain ⟨_,hImage,hMap,hLeft,hRight⟩ := radiusCylinder_boundary_label_inverse hSource hC
  let I := Set.Icc C.a0 C.a1
  let J := Set.Icc (C.boundary C.a0) (C.boundary C.a1)
  let e : I ≃ J := {
    toFun := fun u => ⟨C.boundary u, by dsimp [J]; rw [←hImage]; exact ⟨u,u.property,rfl⟩⟩
    invFun := fun v => ⟨radiusCylinderBoundaryInverse C v,hMap v v.property⟩
    left_inv := fun u => Subtype.ext (hLeft u u.property)
    right_inv := fun v => Subtype.ext (hRight v v.property) }
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hCont := radiusCylinder_boundary_continuousOn hSource hC
  have he : Continuous e := hCont.domRestrict.subtype_mk _
  have hInv : Continuous (fun v : J => radiusCylinderBoundaryInverse C v) :=
    he.continuous_symm_of_equiv_compact_to_t2.subtype_val
  exact continuousOn_iff_continuous_domRestrict.mpr hInv

/-- Entered-ray time is the concrete composition of boundary time and entry inverse. -/
def radiusCylinderIncomingTime (F : NullFields) (C : Internal.RadiusCylinder) (v : ℝ) : ℝ :=
  radiusCylinderBoundaryTime F C (radiusCylinderBoundaryInverse C v)

/-- The entering-ray time is continuous on its actual entry interval. -/
theorem radiusCylinder_incomingTime_continuousOn {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C) :
    ContinuousOn (radiusCylinderIncomingTime F C)
      (Set.Icc (C.boundary C.a0) (C.boundary C.a1)) := by
  have hTime := (radiusCylinder_boundaryTime_calculus hSource hC).2.1.continuousOn
  have hInv := radiusCylinder_boundaryInverse_continuousOn hSource hC
  have hMap := (radiusCylinder_boundary_label_inverse hSource hC).2.2.1
  exact hTime.comp hInv hMap

end ExtensionPrinciple.Proofs
