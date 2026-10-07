import ExtensionPrinciple.Proofs.SourceTranslation
import ExtensionPrinciple.Internal.CylinderChart
import Mathlib.Tactic.Linarith

/-! Internal translation/restriction bridge for the source-local observation
arguments at latest TeX801–850,1030–1150. It transports existing source laws
and does not assume or prove any BV black box. -/
namespace ExtensionPrinciple.Proofs

/-- The same concrete cylinder in the translated null labels. -/
def translatedCylinder (a : ℝ) (C : Internal.RadiusCylinder) : Internal.RadiusCylinder :=
  ⟨C.a0-a,C.a1-a,C.radius,fun u => C.boundary (u+a)-a⟩

/-- Off-axis points are unchanged by deleting the closed triangle's final axis point. -/
theorem original_normalized_offAxis_iff (D : TriangleDomain) (p : Point) :
    p ∈ (originalTriangle (D.initial-D.endpoint)).offAxis ↔
      shiftPoint D.endpoint p ∈ D.offAxis := by
  rcases D with ⟨a,b,future⟩
  cases future <;>
    dsimp [originalTriangle,puncturedTriangle,TriangleDomain.offAxis,
      TriangleDomain.points,shiftPoint] <;>
    constructor <;> rintro ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ <;>
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;>
    simp only [Set.mem_ofPred_eq] at * <;> linarith

/-- Translate an arbitrary source domain to endpoint zero and restrict its axis endpoint. -/
theorem source_solution_original_normalization {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) :
    Internal.SourceSolution (originalTriangle (D.initial-D.endpoint))
      (translatedFields D.endpoint F) := by
  apply source_solution_restrict (D := translatedDomain D.endpoint D)
    (hSource := source_solution_translated D.endpoint hSource)
  rcases D with ⟨a,b,future⟩
  cases future <;>
    dsimp [originalTriangle,puncturedTriangle,translatedDomain,TriangleDomain.points] <;>
    intro p hp <;> rcases hp with ⟨h₁,h₂,h₃,h₄⟩ <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- A positive-radius source boundary stays in the original punctured domain after translation. -/
theorem radiusCylinder_original_normalization {D : TriangleDomain} {F : NullFields}
    {C : Internal.RadiusCylinder} (hC : Internal.IsRadiusCylinder D F C) :
    Internal.IsRadiusCylinder (originalTriangle (D.initial-D.endpoint))
      (translatedFields D.endpoint F) (translatedCylinder D.endpoint C) := by
  refine ⟨by dsimp [translatedCylinder]; linarith only [hC.1],hC.2.1,?_⟩
  intro u hu
  have huOld : u+D.endpoint ∈ Set.Icc C.a0 C.a1 := by
    dsimp [translatedCylinder] at hu
    constructor <;> linarith only [hu.1,hu.2]
  have hOld := hC.2.2 (u+D.endpoint) huOld
  refine ⟨?_,?_⟩
  · apply (original_normalized_offAxis_iff D _).mpr
    simpa only [shiftPoint,translatedCylinder,sub_add_cancel] using hOld.1
  · simpa only [translatedFields,translatedField,translatedCylinder,sub_add_cancel] using hOld.2

end ExtensionPrinciple.Proofs
