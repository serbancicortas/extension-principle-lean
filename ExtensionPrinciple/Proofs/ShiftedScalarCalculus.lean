import ExtensionPrinciple.Proofs.RadialCalculus
import ExtensionPrinciple.Internal.BoundaryEnergy

/-! Actual-slice calculus for the frozen shifted scalar ψ=r(φ−c). -/

noncomputable section
namespace ExtensionPrinciple.Proofs

theorem shiftedScalar_uLaw_on_domain {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) (c : ℝ) {p : Point}
    (hp : p ∈ D.points) :
    HasDerivWithinAt (fun u => Internal.shiftedScalar F c u p.2)
      (F.nu p.1 p.2 * (F.phi p.1 p.2 - c) + F.zeta p.1 p.2)
      (D.uSlice p.2) p.1 := by
  rcases hSource with ⟨⟨hLambdaC1, hNuC1, hPhiC1, hThetaC1, hZetaC1⟩,
    hCentre, hSigns, ⟨hRadiusU, _, hScalarU, _, _, _, _, _, _, _⟩⟩
  by_cases huv : p.1 < p.2
  · have hpOff : p ∈ D.offAxis := ⟨hp, huv⟩
    have hRadiusPos := hCentre.2.2.2.2 p hpOff
    have hRadius := hRadiusU p hp
    have hPhi := (hScalarU p hpOff).sub_const c
    have hProduct := hRadius.mul hPhi
    change HasDerivWithinAt (fun u => F.r u p.2 * (F.phi u p.2 - c)) _ _ _ at hProduct
    convert hProduct using 1
    · rfl
    · field_simp [ne_of_gt hRadiusPos]
  · have hUV : p.1 = p.2 := le_antisymm hp.2.1 (le_of_not_gt huv)
    rcases p with ⟨u, v⟩
    change u = v at hUV
    subst v
    have hpDiag : (u, u) ∈ D.points := hp
    rcases hCentre.2.2.2.1 u hpDiag with ⟨hRadiusZero, _, _, hZetaZero⟩
    have hRadius := hRadiusU (u, u) hp
    have hPhiDiff := (C1On_uSlice hPhiC1 u).differentiableOn_one u
      (show u ∈ D.uSlice u from hp)
    have hPhi := hPhiDiff.hasDerivWithinAt.sub_const c
    have hProduct := hRadius.mul hPhi
    change HasDerivWithinAt (fun x => F.r x u * (F.phi x u - c)) _ _ _ at hProduct
    convert hProduct using 1
    · rfl
    · rw [hRadiusZero, hZetaZero]
      ring

theorem shiftedScalar_vLaw_on_domain {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) (c : ℝ) {p : Point}
    (hp : p ∈ D.points) :
    HasDerivWithinAt (Internal.shiftedScalar F c p.1)
      (F.lambda p.1 p.2 * (F.phi p.1 p.2 - c) + F.theta p.1 p.2)
      (D.vSlice p.1) p.2 := by
  rcases hSource with ⟨⟨hLambdaC1, hNuC1, hPhiC1, hThetaC1, hZetaC1⟩,
    hCentre, hSigns, ⟨_, hRadiusV, _, hScalarV, _, _, _, _, _, _⟩⟩
  by_cases huv : p.1 < p.2
  · have hpOff : p ∈ D.offAxis := ⟨hp, huv⟩
    have hRadiusPos := hCentre.2.2.2.2 p hpOff
    have hRadius := hRadiusV p hp
    have hPhi := (hScalarV p hpOff).sub_const c
    have hProduct := hRadius.mul hPhi
    change HasDerivWithinAt (fun v => F.r p.1 v * (F.phi p.1 v - c)) _ _ _ at hProduct
    convert hProduct using 1
    · rfl
    · field_simp [ne_of_gt hRadiusPos]
  · have hUV : p.1 = p.2 := le_antisymm hp.2.1 (le_of_not_gt huv)
    rcases p with ⟨u, v⟩
    change u = v at hUV
    subst v
    have hpDiag : (u, u) ∈ D.points := hp
    rcases hCentre.2.2.2.1 u hpDiag with ⟨hRadiusZero, _, hThetaZero, _⟩
    have hRadius := hRadiusV (u, u) hp
    have hPhiDiff := (C1On_vSlice hPhiC1 u).differentiableOn_one u
      (show u ∈ D.vSlice u from hp)
    have hPhi := hPhiDiff.hasDerivWithinAt.sub_const c
    have hProduct := hRadius.mul hPhi
    change HasDerivWithinAt (fun x => F.r u x * (F.phi u x - c)) _ _ _ at hProduct
    convert hProduct using 1
    · rfl
    · rw [hRadiusZero, hThetaZero]
      ring

theorem shiftedScalarFirstDerivatives_C1On {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) (c : ℝ) :
    C1On D (fun u v => F.nu u v * (F.phi u v - c) + F.zeta u v) ∧
    C1On D (fun u v => F.lambda u v * (F.phi u v - c) + F.theta u v) := by
  rcases hSource with ⟨⟨hLambda, hNu, hPhi, hTheta, hZeta⟩, _, _, _⟩
  change ContDiffOn ℝ 1 (fun p : Point => F.nu p.1 p.2 *
      (F.phi p.1 p.2 - c) + F.zeta p.1 p.2) D.points ∧
    ContDiffOn ℝ 1 (fun p : Point => F.lambda p.1 p.2 *
      (F.phi p.1 p.2 - c) + F.theta p.1 p.2) D.points
  have hPhiSub : ContDiffOn ℝ 1 (fun p : Point => F.phi p.1 p.2 - c) D.points :=
    hPhi.sub contDiffOn_const
  constructor
  · exact hNu.mul hPhiSub |>.add hZeta
  · exact hLambda.mul hPhiSub |>.add hTheta

theorem shiftedScalarOutgoingDerivative_uLaw_on_domain
    {D : TriangleDomain} {F : NullFields} (hSource : Internal.SourceSolution D F)
    (c : ℝ) {p : Point} (hp : p ∈ D.offAxis) :
    HasDerivWithinAt
      (fun u => F.lambda u p.2 * (F.phi u p.2 - c) + F.theta u p.2)
      (mu F p.1 p.2 * F.lambda p.1 p.2 * F.nu p.1 p.2 /
        ((1 - mu F p.1 p.2) * (F.r p.1 p.2)^2) *
        Internal.shiftedScalar F c p.1 p.2)
      (D.uSlice p.2) p.1 := by
  have hpPoints := hp.1
  rcases hSource with ⟨_, hCentre, hSigns, hEquations⟩
  rcases hEquations with ⟨_, _, hScalarU, _, hLambdaU, _, _, _, hThetaU, _⟩
  rcases hSigns p hpPoints with ⟨hLambdaPos, _, _, hMuLt⟩
  have hRadiusPos := hCentre.2.2.2.2 p hp
  have hOneMinusPos : 0 < 1 - mu F p.1 p.2 := sub_pos.mpr hMuLt
  have hLambda := hLambdaU p hp
  have hPhi := (hScalarU p hp).sub_const c
  have hTheta := hThetaU p hp
  have hProduct := (hLambda.mul hPhi).add hTheta
  change HasDerivWithinAt
    (fun u => F.lambda u p.2 * (F.phi u p.2 - c) + F.theta u p.2)
    _ _ _ at hProduct
  convert hProduct using 1
  dsimp [focusingCoefficient, Internal.shiftedScalar]
  field_simp [ne_of_gt hRadiusPos, ne_of_gt hOneMinusPos]
  ring

end ExtensionPrinciple.Proofs
