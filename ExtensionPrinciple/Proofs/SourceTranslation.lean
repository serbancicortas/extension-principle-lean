import ExtensionPrinciple.Proofs.TranslationCalculus

/-! Source-solution translation without rescaling. Source: latest TeX
lines 58–117, 379–415 and 1931–1945. The ten imported primitive laws are
transported from explicit hypotheses; none is proved without its input.
No uniform bound, gauge, BV transport equation or extension theorem is assumed. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

theorem primitive_field_equations_translated {D : TriangleDomain} {F : NullFields}
    (c : ℝ) (hEquations : PrimitiveFieldEquations D F) :
    PrimitiveFieldEquations (translatedDomain c D) (translatedFields c F) := by
  have hPoints : shiftPoint c ⁻¹' D.points = (translatedDomain c D).points := by
    ext p
    exact (translatedDomain_points_iff c D p).symm
  have hOff : shiftPoint c ⁻¹' D.offAxis = (translatedDomain c D).offAxis := by
    ext p
    exact (translatedDomain_offAxis_iff c D p).symm
  have hFocus : focusingCoefficient (translatedFields c F) =
      translatedField c (focusingCoefficient F) := by
    funext u v
    simp only [focusingCoefficient, mu_translatedFields]
    rfl
  rcases hEquations with ⟨hRadiusU, hRadiusV, hScalarU, hScalarV,
    hLambdaU, hNuV, hMassU, hMassV, hThetaU, hZetaV⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change HasULaw (translatedDomain c D) (translatedField c F.r)
      (translatedField c F.nu) (translatedDomain c D).points
    simpa only [hPoints] using hasULaw_translatedField c hRadiusU
  · change HasVLaw (translatedDomain c D) (translatedField c F.r)
      (translatedField c F.lambda) (translatedDomain c D).points
    simpa only [hPoints] using hasVLaw_translatedField c hRadiusV
  · change HasULaw (translatedDomain c D) (translatedField c F.phi)
      (translatedField c (fun u v => F.zeta u v / F.r u v))
      (translatedDomain c D).offAxis
    simpa only [hOff] using hasULaw_translatedField c hScalarU
  · change HasVLaw (translatedDomain c D) (translatedField c F.phi)
      (translatedField c (fun u v => F.theta u v / F.r u v))
      (translatedDomain c D).offAxis
    simpa only [hOff] using hasVLaw_translatedField c hScalarV
  · rw [LambdaULaw, hFocus]
    change HasULaw (translatedDomain c D) (translatedField c F.lambda)
      (translatedField c (focusingCoefficient F)) (translatedDomain c D).offAxis
    simpa only [hOff] using hasULaw_translatedField c hLambdaU
  · rw [NuVLaw, hFocus]
    change HasVLaw (translatedDomain c D) (translatedField c F.nu)
      (translatedField c (focusingCoefficient F)) (translatedDomain c D).offAxis
    simpa only [hOff] using hasVLaw_translatedField c hNuV
  · simp only [MassULaw, mu_translatedFields]
    change HasULaw (translatedDomain c D) (translatedField c F.m)
      (translatedField c (fun u v =>
        (1 - mu F u v) * (F.zeta u v)^2 / (2 * F.nu u v)))
      (translatedDomain c D).offAxis
    simpa only [hOff] using hasULaw_translatedField c hMassU
  · simp only [MassVLaw, mu_translatedFields]
    change HasVLaw (translatedDomain c D) (translatedField c F.m)
      (translatedField c (fun u v =>
        (1 - mu F u v) * (F.theta u v)^2 / (2 * F.lambda u v)))
      (translatedDomain c D).offAxis
    simpa only [hOff] using hasVLaw_translatedField c hMassV
  · change HasULaw (translatedDomain c D) (translatedField c F.theta)
      (translatedField c (fun u v => -F.lambda u v * F.zeta u v / F.r u v))
      (translatedDomain c D).offAxis
    simpa only [hOff] using hasULaw_translatedField c hThetaU
  · change HasVLaw (translatedDomain c D) (translatedField c F.zeta)
      (translatedField c (fun u v => -F.nu u v * F.theta u v / F.r u v))
      (translatedDomain c D).offAxis
    simpa only [hOff] using hasVLaw_translatedField c hZetaV

theorem source_solution_translated {D : TriangleDomain} {F : NullFields}
    (c : ℝ) (hSource : Internal.SourceSolution D F) :
    Internal.SourceSolution (translatedDomain c D) (translatedFields c F) := by
  rcases hSource with ⟨⟨hLambda, hNu, hPhi, hTheta, hZeta⟩,
    ⟨hRadiusCont, hMassCont, hMuCont, hAxis, hRadiusPos⟩, hSigns, hEquations⟩
  have hMuNew : ContinuousOn
      (fun p : Point => mu (translatedFields c F) p.1 p.2)
      (translatedDomain c D).points := by
    simpa only [mu_translatedFields, translatedField] using
      translatedField_continuousOn c hMuCont
  refine ⟨⟨translatedField_C1On c hLambda, translatedField_C1On c hNu,
    translatedField_C1On c hPhi, translatedField_C1On c hTheta,
    translatedField_C1On c hZeta⟩, ?_, ?_,
    primitive_field_equations_translated c hEquations⟩
  · refine ⟨translatedField_continuousOn c hRadiusCont,
      translatedField_continuousOn c hMassCont, hMuNew, ?_, ?_⟩
    · intro u hu
      exact hAxis (u + c) ((translatedDomain_points_iff c D (u, u)).mp hu)
    · intro p hp
      exact hRadiusPos (shiftPoint c p) ((translatedDomain_offAxis_iff c D p).mp hp)
  · intro p hp
    have hOld := hSigns (shiftPoint c p) ((translatedDomain_points_iff c D p).mp hp)
    change 0 < translatedField c F.lambda p.1 p.2 ∧
      translatedField c F.nu p.1 p.2 < 0 ∧
      0 ≤ mu (translatedFields c F) p.1 p.2 ∧
      mu (translatedFields c F) p.1 p.2 < 1
    rw [mu_translatedFields]
    exact hOld

end ExtensionPrinciple.Proofs
