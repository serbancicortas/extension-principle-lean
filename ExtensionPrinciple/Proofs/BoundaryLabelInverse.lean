import ExtensionPrinciple.Proofs.CylinderBoundaryRegularity
import ExtensionPrinciple.Proofs.CylinderTraceContinuity
import ExtensionPrinciple.Internal.CylinderChart
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Set.Function

/-! The inverse characteristic label on a regular radius cylinder.

Source: latest TeX 824–850.  The inverse is the concrete `Function.invFunOn`
of the supplied boundary map on its actual closed interval. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Topology

/-- Concrete inverse entry label, defined by choice only on the boundary's
actual interval of definition. -/
def radiusCylinderBoundaryInverse (C : Internal.RadiusCylinder) : ℝ → ℝ :=
  Function.invFunOn C.boundary (Set.Icc C.a0 C.a1)

/-- The cylinder boundary is strictly increasing, maps its interval onto the
closed interval between its endpoint labels, and its concrete `invFunOn`
provides both inverse identities on those intervals. -/
theorem radiusCylinder_boundary_label_inverse {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) :
    StrictMonoOn C.boundary (Set.Icc C.a0 C.a1) ∧
    C.boundary '' Set.Icc C.a0 C.a1 =
      Set.Icc (C.boundary C.a0) (C.boundary C.a1) ∧
    (∀ v ∈ Set.Icc (C.boundary C.a0) (C.boundary C.a1),
      radiusCylinderBoundaryInverse C v ∈ Set.Icc C.a0 C.a1) ∧
    (∀ u ∈ Set.Icc C.a0 C.a1,
      radiusCylinderBoundaryInverse C (C.boundary u) = u) ∧
    (∀ v ∈ Set.Icc (C.boundary C.a0) (C.boundary C.a1),
      C.boundary (radiusCylinderBoundaryInverse C v) = v) := by
  let I := Set.Icc C.a0 C.a1
  let J := Set.Icc (C.boundary C.a0) (C.boundary C.a1)
  have hBoundaryContinuous : ContinuousOn C.boundary I :=
    radiusCylinder_boundary_continuousOn hSource hC
  have hStrict : StrictMonoOn C.boundary I := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (D := I)
      (f' := fun u => -F.nu u (C.boundary u) / F.lambda u (C.boundary u))
      (convex_Icc C.a0 C.a1) hBoundaryContinuous ?_ ?_
    · intro u hu
      have huI : u ∈ I := interior_subset hu
      exact (radiusCylinder_boundary_hasDerivWithinAt hSource hC huI).mono
        (interior_subset : interior I ⊆ I)
    · intro u hu
      have huI : u ∈ I := interior_subset hu
      have hOff := (hC.2.2 u huI).1
      have hSigns := hSource.2.2.1 (u, C.boundary u) hOff.1
      exact div_pos (neg_pos.mpr hSigns.2.1) hSigns.1
  have hImage : C.boundary '' I = J :=
    hBoundaryContinuous.image_Icc_of_monotoneOn hC.1.le hStrict.monotoneOn
  have hSurj : Set.SurjOn C.boundary I J := by
    intro v hv
    rw [hImage]
    exact hv
  have hInvMap : Set.MapsTo (radiusCylinderBoundaryInverse C) J I :=
    hSurj.mapsTo_invFunOn
  have hLeft : Set.LeftInvOn (radiusCylinderBoundaryInverse C) C.boundary I :=
    hStrict.injOn.leftInvOn_invFunOn
  have hRight : Set.RightInvOn (radiusCylinderBoundaryInverse C) C.boundary J :=
    hSurj.rightInvOn_invFunOn
  exact ⟨hStrict, hImage, hInvMap, hLeft, hRight⟩

end ExtensionPrinciple.Proofs
