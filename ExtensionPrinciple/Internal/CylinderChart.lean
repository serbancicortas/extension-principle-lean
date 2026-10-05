import ExtensionPrinciple.Internal.BasicCalculus

/-! Concrete cylinder and boundary-measure vocabulary. Source: TeX 433–505,801–893.
Graph ownership: P07. Boundary functions are explicit coordinates, not selected
from an unproved existence theorem. Their existence is a conclusion of P03.
No derivative, energy, integrability, or estimate is assumed of a boundary function. -/

noncomputable section
namespace ExtensionPrinciple.Internal
open MeasureTheory

/-- Raw radius-cylinder coordinates; validity is the literal level-set predicate below. -/
structure RadiusCylinder where
  a0 : ℝ
  a1 : ℝ
  radius : ℝ
  boundary : ℝ → ℝ

/-- A contained regular cylinder with its boundary defined by r(u,v_b(u))=b. -/
def IsRadiusCylinder (D : TriangleDomain) (F : NullFields) (C : RadiusCylinder) : Prop :=
  C.a0 < C.a1 ∧ 0 < C.radius ∧
    ∀ u ∈ Set.Icc C.a0 C.a1,
      (u, C.boundary u) ∈ D.offAxis ∧ F.r u (C.boundary u) = C.radius

/-- Entire radius interior, including the regular axis, rather than just the boundary. -/
def cylinderPoints (D : TriangleDomain) (F : NullFields) (C : RadiusCylinder) : Set Point :=
  {p | p ∈ D.points ∧ p.1 ∈ Set.Icc C.a0 C.a1 ∧ F.r p.1 p.2 ≤ C.radius}

/-- Trace uses the supplied concrete null-label curve only on its stated interval. -/
def boundaryTrace (C : RadiusCylinder) (f : ScalarField) (u : ℝ) : ℝ := f u (C.boundary u)

/-- Literal positive boundary measure dτ_b=(-ν_b)du, restricted to this cylinder. -/
def boundaryMeasure (F : NullFields) (C : RadiusCylinder) : Measure ℝ :=
  (volume.restrict (Set.Icc C.a0 C.a1)).withDensity
    (fun u => ENNReal.ofReal (-boundaryTrace C F.nu u))

/-- Original-u expression for boundary duration between ordered interior endpoints. -/
def boundaryDuration (F : NullFields) (C : RadiusCylinder) (a b : ℝ) : ℝ :=
  ∫ u in Set.Icc a b, -boundaryTrace C F.nu u

/-- Source geometric ray comparison and arrival assertions, at one radius. -/
def RayGeometry (F : NullFields) (C : RadiusCylinder) (K : ℝ) : Prop :=
  (∀ u0 ∈ Set.Icc C.a0 C.a1, ∀ u ∈ Set.Icc u0 (min C.a1 (C.boundary u0)),
    F.lambda u0 (C.boundary u0) / F.lambda u (C.boundary u0) ≤ K) ∧
  (∀ u0 ∈ Set.Icc C.a0 C.a1,
    K * C.radius ≤ boundaryDuration F C u0 C.a1 →
      C.boundary u0 ∈ Set.Icc u0 C.a1 ∧
      boundaryDuration F C u0 (C.boundary u0) ≤ K * C.radius)

/-- TeX 859–891: nondegeneracy and the same geometry on every contained smaller cylinder.
These are source-local conditional cylinder premises, produced by P03/P07 in root use. -/
def CylinderGeometry (D : TriangleDomain) (F : NullFields) (C : RadiusCylinder)
    (κ K : ℝ) : Prop :=
  (∀ p ∈ cylinderPoints D F C, κ ≤ 1 - mu F p.1 p.2) ∧
  ∀ C' : RadiusCylinder, IsRadiusCylinder D F C' →
    C.a0 ≤ C'.a0 → C'.a1 ≤ C.a1 → C'.radius ≤ C.radius → RayGeometry F C' K

end ExtensionPrinciple.Internal
