import ExtensionPrinciple.Proofs.CylinderIntegralTranslation
import ExtensionPrinciple.Proofs.TranslationRoundtrip
import Mathlib.Tactic.Linarith

/-! Internal transport of the literal conditional cylinder geometry at
latest TeX801–850,859–891. The source supplies this geometry in P11; this
module transports its complete predicate, rather than assuming a new bound. -/
namespace ExtensionPrinciple.Proofs

theorem translatedCylinder_roundtrip (a : ℝ) (C : Internal.RadiusCylinder) :
    translatedCylinder (-a) (translatedCylinder a C) = C := by
  cases C
  simp [translatedCylinder]

/-- Transport the actual incoming-ray comparisons and arrival budgets. -/
theorem rayGeometry_translatedCylinder (a : ℝ) {F : NullFields}
    {C : Internal.RadiusCylinder} {K : ℝ} (hRay : Internal.RayGeometry F C K) :
    Internal.RayGeometry (translatedFields a F) (translatedCylinder a C) K := by
  constructor
  · intro u0 hu0 u hu
    have hu0Old : u0+a ∈ Set.Icc C.a0 C.a1 := by
      dsimp [translatedCylinder] at hu0
      constructor <;> linarith only [hu0.1,hu0.2]
    have hUpper := le_min_iff.mp hu.2
    have huOld : u+a ∈ Set.Icc (u0+a) (min C.a1 (C.boundary (u0+a))) := by
      dsimp [translatedCylinder] at hUpper
      refine ⟨by linarith only [hu.1],le_min ?_ ?_⟩ <;>
        linarith only [hUpper.1,hUpper.2]
    simpa only [translatedFields,translatedField,translatedCylinder,sub_add_cancel] using
      hRay.1 (u0+a) hu0Old (u+a) huOld
  · intro u0 hu0 hBudget
    have hu0Old : u0+a ∈ Set.Icc C.a0 C.a1 := by
      dsimp [translatedCylinder] at hu0
      constructor <;> linarith only [hu0.1,hu0.2]
    have hDuration := boundaryDuration_translatedCylinder a F C hu0Old.2
    simp only [add_sub_cancel_right] at hDuration
    have hBudgetOld : K*C.radius ≤ Internal.boundaryDuration F C (u0+a) C.a1 := by
      change K*C.radius ≤ Internal.boundaryDuration (translatedFields a F)
        (translatedCylinder a C) u0 (C.a1-a) at hBudget
      rw [hDuration] at hBudget
      exact hBudget
    have hArrival := hRay.2 (u0+a) hu0Old hBudgetOld
    refine ⟨?_,?_⟩
    · dsimp [translatedCylinder]
      constructor <;> linarith only [hArrival.1.1,hArrival.1.2]
    · have hTransport := boundaryDuration_translatedCylinder a F C hArrival.1.1
      simp only [add_sub_cancel_right] at hTransport
      change Internal.boundaryDuration (translatedFields a F) (translatedCylinder a C)
        u0 (C.boundary (u0+a)-a) ≤ K*C.radius
      rw [hTransport]
      exact hArrival.2

/-- Recover the original-domain cylinder from a valid normalized one. -/
theorem radiusCylinder_from_original_normalization {D : TriangleDomain} {F : NullFields}
    {C : Internal.RadiusCylinder}
    (hC : Internal.IsRadiusCylinder (originalTriangle (D.initial-D.endpoint))
      (translatedFields D.endpoint F) C) :
    Internal.IsRadiusCylinder D F (translatedCylinder (-D.endpoint) C) := by
  let a := D.endpoint
  refine ⟨by dsimp [translatedCylinder]; linarith only [hC.1],hC.2.1,?_⟩
  intro u hu
  have huNew : u-a ∈ Set.Icc C.a0 C.a1 := by
    dsimp [translatedCylinder] at hu
    constructor <;> linarith only [hu.1,hu.2]
  have hNew := hC.2.2 (u-a) huNew
  refine ⟨?_,?_⟩
  · have hOld := (original_normalized_offAxis_iff D (u-a,C.boundary (u-a))).mp hNew.1
    simpa only [shiftPoint,translatedCylinder,sub_neg_eq_add,←sub_eq_add_neg,sub_add_cancel,a] using hOld
  · simpa only [translatedFields,translatedField,translatedCylinder,
      sub_neg_eq_add,←sub_eq_add_neg,sub_add_cancel,a] using hNew.2

end ExtensionPrinciple.Proofs
