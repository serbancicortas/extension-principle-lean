import ExtensionPrinciple.Proofs.ShiftedScalarCalculus
import ExtensionPrinciple.Proofs.GenericReducedIdentities

/-! Concrete original-coordinate wave potential and the shifted scalar wave law.
Source: latest TeX 908–918 and 1107–1138. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The null-coordinate potential in the sideways wave equation. -/
def sidewaysWavePotential0 (F : NullFields) (u v : ℝ) : ℝ :=
  -(mu F u v * F.lambda u v * F.nu u v) /
    ((1 - mu F u v) * (F.r u v)^2)

/-- The concrete potential is continuous on the original off-axis source. -/
theorem source_sidewaysWavePotential0_continuousOn_original_offAxis
    {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F) :
    ContinuousOn (fun p : Point => sidewaysWavePotential0 F p.1 p.2)
      (originalTriangle ui).offAxis := by
  rcases hSource with ⟨⟨hLambdaC1, hNuC1, _, _, _⟩,
    hCentre, hSigns, _⟩
  rcases hCentre with ⟨hRadiusC0, _, hMuC0, _, hRadiusPos⟩
  have hLambdaC0 : ContinuousOn (fun p : Point => F.lambda p.1 p.2)
      (originalTriangle ui).offAxis :=
    hLambdaC1.continuousOn.mono fun _ hp => hp.1
  have hNuC0 : ContinuousOn (fun p : Point => F.nu p.1 p.2)
      (originalTriangle ui).offAxis :=
    hNuC1.continuousOn.mono fun _ hp => hp.1
  have hMuC0' : ContinuousOn (fun p : Point => mu F p.1 p.2)
      (originalTriangle ui).offAxis := hMuC0.mono fun _ hp => hp.1
  have hRadiusC0' : ContinuousOn (fun p : Point => F.r p.1 p.2)
      (originalTriangle ui).offAxis := hRadiusC0.mono fun _ hp => hp.1
  have hMarginC0 : ContinuousOn
      (fun p : Point => 1 - mu F p.1 p.2) (originalTriangle ui).offAxis :=
    continuousOn_const.sub hMuC0'
  have hNumeratorC0 : ContinuousOn
      (fun p : Point => -(mu F p.1 p.2 * F.lambda p.1 p.2 * F.nu p.1 p.2))
      (originalTriangle ui).offAxis := (hMuC0'.mul hLambdaC0).mul hNuC0 |>.neg
  have hDenominatorC0 : ContinuousOn
      (fun p : Point => (1 - mu F p.1 p.2) * (F.r p.1 p.2)^2)
      (originalTriangle ui).offAxis := hMarginC0.mul (hRadiusC0'.pow 2)
  change ContinuousOn
    (fun p : Point =>
      -(mu F p.1 p.2 * F.lambda p.1 p.2 * F.nu p.1 p.2) /
        ((1 - mu F p.1 p.2) * (F.r p.1 p.2)^2))
    (originalTriangle ui).offAxis
  refine hNumeratorC0.div hDenominatorC0 ?_
  intro p hp
  have hSignsAt := hSigns p hp.1
  have hMarginPos : 0 < 1 - mu F p.1 p.2 := sub_pos.mpr hSignsAt.2.2.2
  have hRPos := hRadiusPos p hp
  exact ne_of_gt (mul_pos hMarginPos (sq_pos_of_pos hRPos))

/-- The source signs and regular-centre mass law make the potential nonnegative. -/
theorem source_sidewaysWavePotential0_nonneg_original_offAxis
    {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    {p : Point} (hp : p ∈ (originalTriangle ui).offAxis) :
    0 ≤ sidewaysWavePotential0 F p.1 p.2 := by
  have hSigns := hSource.2.2.1 p hp.1
  have hRadiusPos := hSource.2.1.2.2.2.2 p hp
  have hMarginPos : 0 < 1 - mu F p.1 p.2 := sub_pos.mpr hSigns.2.2.2
  have hNumeratorNonneg :
      0 ≤ -(mu F p.1 p.2 * F.lambda p.1 p.2 * F.nu p.1 p.2) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hSigns.2.2.1 hSigns.1.le) hSigns.2.1.le)
  exact div_nonneg hNumeratorNonneg
    (mul_nonneg hMarginPos.le (sq_nonneg (F.r p.1 p.2)))

/-- The shifted scalar obeys the source wave equation with the concrete
nonnegative potential `V₀`: its outgoing first derivative differentiates in
the incoming direction as `-V₀ ψ`. -/
theorem shiftedScalarOutgoingDerivative_eq_neg_sidewaysWavePotential0
    {D : TriangleDomain} {F : NullFields} (hSource : Internal.SourceSolution D F)
    (c : ℝ) {p : Point} (hp : p ∈ D.offAxis) :
    HasDerivWithinAt
      (fun u => F.lambda u p.2 * (F.phi u p.2 - c) + F.theta u p.2)
      (-sidewaysWavePotential0 F p.1 p.2 * Internal.shiftedScalar F c p.1 p.2)
      (D.uSlice p.2) p.1 := by
  have hLaw := shiftedScalarOutgoingDerivative_uLaw_on_domain hSource c hp
  apply hLaw.congr_deriv
  dsimp [sidewaysWavePotential0]
  ring

end ExtensionPrinciple.Proofs
