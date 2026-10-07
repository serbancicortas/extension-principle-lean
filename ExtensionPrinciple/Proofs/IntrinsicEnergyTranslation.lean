import ExtensionPrinciple.Proofs.CylinderIntegralTranslation
import ExtensionPrinciple.Internal.BoundaryEnergy
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Exact translation of the literal intrinsic energy and extended boundary
variation. These identities are structural and require no source estimates or
variation-finiteness premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem intrinsicBoundaryEnergy_translatedCylinder (c : ℝ) (F : NullFields)
    (C : Internal.RadiusCylinder) (u : ℝ) :
    Internal.intrinsicBoundaryEnergy (translatedFields c F) (translatedCylinder c C) (u-c) =
      Internal.intrinsicBoundaryEnergy F C u := by
  have hRatio :
      Internal.boundaryTrace (translatedCylinder c C)
        (scalarRatio (translatedFields c F)) (u-c) =
        Internal.boundaryTrace C (scalarRatio F) u := by
    simp only [Internal.boundaryTrace, translatedCylinder, scalarRatio,
      translatedFields, translatedField, sub_add_cancel]
  have hMu :
      Internal.boundaryTrace (translatedCylinder c C)
        (mu (translatedFields c F)) (u-c) =
        Internal.boundaryTrace C (mu F) u := by
    simp only [Internal.boundaryTrace, translatedCylinder, mu_translatedFields,
      sub_add_cancel]
  change C.radius / 2 *
      ((Internal.boundaryTrace (translatedCylinder c C)
          (scalarRatio (translatedFields c F)) (u-c))^2 -
        Real.log (1 - Internal.boundaryTrace (translatedCylinder c C)
          (mu (translatedFields c F)) (u-c))) =
    C.radius / 2 *
      ((Internal.boundaryTrace C (scalarRatio F) u)^2 -
        Real.log (1 - Internal.boundaryTrace C (mu F) u))
  rw [hRatio, hMu]

theorem boundaryVariation_translatedCylinder (c : ℝ) (F : NullFields)
    (C : Internal.RadiusCylinder) (a b : ℝ) :
    Internal.boundaryVariation (translatedFields c F) (translatedCylinder c C)
        (a-c) (b-c) = Internal.boundaryVariation F C a b := by
  let φ : ℝ → ℝ := fun x => x+c
  let g : ℝ → ℝ := Internal.boundaryTrace C (alphaRatio F)
  have hTrace :
      Internal.boundaryTrace (translatedCylinder c C)
        (alphaRatio (translatedFields c F)) = g ∘ φ := by
    funext x
    simp only [g, φ, Function.comp_apply, Internal.boundaryTrace,
      translatedCylinder, alphaRatio, alpha, translatedFields,
      translatedField, sub_add_cancel]
  have hImage : φ '' Set.Icc (a-c) (b-c) = Set.Icc a b := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [Set.mem_Icc] at hy ⊢
      constructor <;> dsimp [φ] at * <;> linarith
    · intro hx
      simp only [Set.mem_Icc] at hx
      refine ⟨x-c, ?_, ?_⟩
      · simp only [Set.mem_Icc]
        constructor <;> linarith
      · dsimp [φ]
        ring
  have hMono : MonotoneOn φ (Set.Icc (a-c) (b-c)) := by
    intro x hx y hy hxy
    change x+c ≤ y+c
    linarith only [hxy]
  rw [Internal.boundaryVariation, Internal.boundaryVariation, hTrace]
  exact eVariationOn.comp_eq_of_monotoneOn g φ hMono |>.trans (by rw [hImage])

theorem variationValue_translatedCylinder (c : ℝ) (F : NullFields)
    (C : Internal.RadiusCylinder) (a b V : ℝ)
    (hV : Internal.IsVariationValue F C a b V) :
    Internal.IsVariationValue (translatedFields c F) (translatedCylinder c C)
        (a-c) (b-c) V := by
  constructor
  · exact hV.1
  · rw [boundaryVariation_translatedCylinder]
    exact hV.2

end ExtensionPrinciple.Proofs
