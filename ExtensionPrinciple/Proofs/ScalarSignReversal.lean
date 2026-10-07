import ExtensionPrinciple.Proofs.BoundaryObservationDerivatives
import ExtensionPrinciple.Proofs.BoundaryObservationContinuity
import Mathlib.Tactic.Ring

/-! Internal scalar-sign symmetry used at latest TeX1109–1111. Every
primitive differential law is transported from the explicit source solution;
no imported BV result is proved or assumed as a global axiom. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Reverse the scalar and its first derivatives, preserving geometry. -/
def negatedScalarFields (F : NullFields) : NullFields :=
  ⟨F.r,F.m,fun u v => -F.phi u v,F.lambda,F.nu,
    fun u v => -F.theta u v,fun u v => -F.zeta u v⟩

private theorem mu_negatedScalarFields (F : NullFields) (u v : ℝ) :
    mu (negatedScalarFields F) u v = mu F u v := rfl

theorem scalarRatio_negatedScalarFields (F : NullFields) (u v : ℝ) :
    scalarRatio (negatedScalarFields F) u v = -scalarRatio F u v := by
  simp only [scalarRatio,negatedScalarFields,neg_div]

theorem alphaRatio_negatedScalarFields (F : NullFields) (u v : ℝ) :
    alphaRatio (negatedScalarFields F) u v = -alphaRatio F u v := by
  dsimp [alphaRatio,alpha,negatedScalarFields]
  rw [div_eq_mul_inv,div_eq_mul_inv]
  ring

theorem shiftedScalar_negatedScalarFields (F : NullFields) (c u v : ℝ) :
    Internal.shiftedScalar (negatedScalarFields F) (-c) u v =
      -Internal.shiftedScalar F c u v := by
  dsimp [Internal.shiftedScalar,negatedScalarFields]
  ring

theorem source_solution_negatedScalarFields {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) :
    Internal.SourceSolution D (negatedScalarFields F) := by
  rcases hSource with ⟨⟨hLambda,hNu,hPhi,hTheta,hZeta⟩,
    ⟨hRadius,hMass,hMu,hAxis,hRadiusPos⟩,hSigns,
    ⟨hRadiusU,hRadiusV,hScalarU,hScalarV,hLambdaU,hNuV,hMassU,hMassV,hThetaU,hZetaV⟩⟩
  refine ⟨⟨hLambda,hNu,hPhi.neg,hTheta.neg,hZeta.neg⟩,?_,hSigns,?_,?_⟩
  · refine ⟨hRadius,hMass,hMu,?_,hRadiusPos⟩
    intro u hu
    have hData := hAxis u hu
    simpa only [negatedScalarFields,hData.2.2.1,hData.2.2.2,neg_zero] using hData
  · exact hRadiusU
  · refine ⟨hRadiusV,?_,?_,hLambdaU,hNuV,?_,?_,?_,?_⟩
    · intro p hp
      simp only [negatedScalarFields,neg_div]
      convert (hScalarU p hp).neg using 1
    · intro p hp
      simp only [negatedScalarFields,neg_div]
      convert (hScalarV p hp).neg using 1
    · intro p hp
      change HasDerivWithinAt (fun u => F.m u p.2)
        ((1-mu F p.1 p.2)*(-F.zeta p.1 p.2)^2/(2*F.nu p.1 p.2)) (D.uSlice p.2) p.1
      simpa only [neg_sq] using hMassU p hp
    · intro p hp
      change HasDerivWithinAt (F.m p.1)
        ((1-mu F p.1 p.2)*(-F.theta p.1 p.2)^2/(2*F.lambda p.1 p.2)) (D.vSlice p.1) p.2
      simpa only [neg_sq] using hMassV p hp
    · intro p hp
      simp only [negatedScalarFields,neg_mul,mul_neg,neg_neg]
      convert (hThetaU p hp).neg using 1; simp only [neg_mul,neg_div,neg_neg]
    · intro p hp
      simp only [negatedScalarFields,neg_mul,mul_neg,neg_neg]
      convert (hZetaV p hp).neg using 1; simp only [neg_mul,neg_div,neg_neg]

theorem boundaryObservation_negatedScalarFields (F : NullFields)
    (C : Internal.RadiusCylinder) (c a b : ℝ) :
    Internal.boundaryObservation (negatedScalarFields F) C (-c) a b =
      Internal.boundaryObservation F C c a b := by
  unfold Internal.boundaryObservation
  congr 1
  funext u
  simp only [Internal.boundaryTrace,alphaRatio_negatedScalarFields,
    scalarRatio_negatedScalarFields]
  dsimp only [negatedScalarFields]
  ring

theorem chartShiftedBoundary_negatedScalarFields (F : NullFields)
    (C : Internal.RadiusCylinder) (c s : ℝ) :
    radiusCylinderChartShiftedBoundary (negatedScalarFields F) C (-c) s =
      -radiusCylinderChartShiftedBoundary F C c s := by
  have hInverse : radiusCylinderOutgoingTimeInverse (negatedScalarFields F) C s =
      radiusCylinderOutgoingTimeInverse F C s := rfl
  unfold radiusCylinderChartShiftedBoundary Internal.boundaryTrace
  rw [hInverse]
  exact shiftedScalar_negatedScalarFields F c _ _

end ExtensionPrinciple.Proofs
