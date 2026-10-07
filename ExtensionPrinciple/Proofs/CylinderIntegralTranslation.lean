import ExtensionPrinciple.Proofs.CylinderSourceNormalization
import ExtensionPrinciple.Proofs.BoundaryObservationContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Literal boundary duration and observation translation, used internally to
apply the TeX801–850 invariant boundary formulas in the arbitrary-domain P11
statement. No field regularity or energy estimate is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem boundaryTrace_translatedCylinder (a : ℝ) (C : Internal.RadiusCylinder)
    (f : ScalarField) (u : ℝ) :
    Internal.boundaryTrace (translatedCylinder a C) (translatedField a f) u =
      Internal.boundaryTrace C f (u+a) := by
  simp only [Internal.boundaryTrace,translatedCylinder,translatedField,sub_add_cancel]

private theorem integral_Icc_translation (a x y : ℝ) (f : ℝ → ℝ) (hxy : x ≤ y) :
    (∫ u in Set.Icc (x-a) (y-a), f (u+a)) = ∫ u in Set.Icc x y, f u := by
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (sub_le_sub_right hxy a),
    ←intervalIntegral.integral_of_le hxy]
  simpa only [sub_add_cancel] using
    intervalIntegral.integral_comp_add_right (a := x-a) (b := y-a) f a

theorem boundaryDuration_translatedCylinder (a : ℝ) (F : NullFields)
    (C : Internal.RadiusCylinder) {x y : ℝ} (hxy : x ≤ y) :
    Internal.boundaryDuration (translatedFields a F) (translatedCylinder a C) (x-a) (y-a) =
      Internal.boundaryDuration F C x y := by
  simpa only [Internal.boundaryDuration,Internal.boundaryTrace,translatedFields,
    translatedField,translatedCylinder,sub_add_cancel] using
    integral_Icc_translation a x y (fun u => -Internal.boundaryTrace C F.nu u) hxy

theorem boundaryObservation_translatedCylinder (a : ℝ) (F : NullFields)
    (C : Internal.RadiusCylinder) (c : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    Internal.boundaryObservation (translatedFields a F) (translatedCylinder a C) c (x-a) (y-a) =
      Internal.boundaryObservation F C c x y := by
  simpa only [Internal.boundaryObservation,sourceBoundaryObservationDensity,
    Internal.boundaryTrace,alphaRatio,alpha,scalarRatio,translatedFields,
    translatedField,translatedCylinder,sub_add_cancel] using
    integral_Icc_translation a x y (sourceBoundaryObservationDensity F C c) hxy

end ExtensionPrinciple.Proofs
