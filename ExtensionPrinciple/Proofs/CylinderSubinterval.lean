import ExtensionPrinciple.Internal.BoundaryEnergy
import ExtensionPrinciple.Internal.CylinderChart

/-! Restrict a certified source cylinder to an actual closed subinterval,
preserving its boundary and radius. The literal trace, duration, observation,
boundary energies, and extended variation are unchanged on that interval.
Source: latest TeX 801–818 and 1589–1661. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- A strict subinterval of a certified radius cylinder is itself certified,
inherits its cylinder geometry, and carries exactly the same boundary data. -/
theorem radiusCylinder_subinterval
    {D : TriangleDomain} {F : NullFields} {C : Internal.RadiusCylinder}
    {κ K a b : ℝ}
    (hC : Internal.IsRadiusCylinder D F C)
    (hGeometry : Internal.CylinderGeometry D F C κ K)
    (hStart : C.a0 ≤ a) (hab : a < b) (hEnd : b ≤ C.a1) :
    ∃ C' : Internal.RadiusCylinder,
      C'.a0 = a ∧ C'.a1 = b ∧ C'.radius = C.radius ∧ C'.boundary = C.boundary ∧
        Internal.IsRadiusCylinder D F C' ∧
        Internal.CylinderGeometry D F C' κ K ∧
        (∀ f u, Internal.boundaryTrace C' f u = Internal.boundaryTrace C f u) ∧
        Internal.boundaryDuration F C' a b = Internal.boundaryDuration F C a b ∧
        (∀ c, Internal.boundaryObservation F C' c a b =
          Internal.boundaryObservation F C c a b) ∧
        (∀ c u, Internal.shiftedBoundaryEnergy F C' c u =
          Internal.shiftedBoundaryEnergy F C c u) ∧
        (∀ u, Internal.intrinsicBoundaryEnergy F C' u =
          Internal.intrinsicBoundaryEnergy F C u) ∧
        Internal.boundaryVariation F C' a b = Internal.boundaryVariation F C a b := by
  let C' : Internal.RadiusCylinder := ⟨a,b,C.radius,C.boundary⟩
  have hC' : Internal.IsRadiusCylinder D F C' := by
    refine ⟨hab,hC.2.1,?_⟩
    intro u hu
    have huOuter : u ∈ Set.Icc C.a0 C.a1 :=
      ⟨hStart.trans hu.1,hu.2.trans hEnd⟩
    exact hC.2.2 u huOuter
  have hGeometry' : Internal.CylinderGeometry D F C' κ K := by
    constructor
    · intro p hp
      change p ∈ D.points ∧ p.1 ∈ Set.Icc a b ∧ F.r p.1 p.2 ≤ C.radius at hp
      have hpOuter : p ∈ Internal.cylinderPoints D F C := by
        change p ∈ D.points ∧ p.1 ∈ Set.Icc C.a0 C.a1 ∧
          F.r p.1 p.2 ≤ C.radius
        exact ⟨hp.1,⟨hStart.trans hp.2.1.1,hp.2.1.2.trans hEnd⟩,hp.2.2⟩
      exact hGeometry.1 p hpOuter
    · intro C'' hC'' hCStart hCEnd hCRadius
      exact hGeometry.2 C'' hC'' (hStart.trans hCStart)
        (hCEnd.trans hEnd) hCRadius
  refine ⟨C',rfl,rfl,rfl,rfl,hC',hGeometry',?_,rfl,?_,?_,?_,rfl⟩
  · intro f u
    rfl
  · intro c
    rfl
  · intro c u
    rfl
  · intro u
    rfl

end ExtensionPrinciple.Proofs
