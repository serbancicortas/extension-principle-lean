import ExtensionPrinciple.Proofs.RadialCalculus

/-! Source reduced identities on arbitrary actual triangle domains. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

theorem mu_eq_mass_ratio_on_domain {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {p : Point} (hp : p ∈ D.points) :
    mu F p.1 p.2 = 2 * F.m p.1 p.2 / F.r p.1 p.2 := by
  rcases p with ⟨u, v⟩
  by_cases huv : u = v
  · subst v
    rcases hSource with ⟨_, hCentre, _, _⟩
    rcases hCentre.2.2.2.1 u hp with ⟨hr, hm, _, _⟩
    simp [mu, hr, hm]
  · simp [mu, huv]

theorem mu_uLaw_from_source_on_domain {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {p : Point}
    (hp : p ∈ D.offAxis) :
    HasDerivWithinAt (fun u => mu F u p.2)
      ((1 - mu F p.1 p.2) * (F.zeta p.1 p.2) ^ 2 /
        (F.nu p.1 p.2 * F.r p.1 p.2) -
        mu F p.1 p.2 * F.nu p.1 p.2 / F.r p.1 p.2)
      (D.uSlice p.2) p.1 := by
  have hpPoints : p ∈ D.points := hp.1
  have hSourceOriginal := hSource
  rcases hSource with ⟨_, hCentre, hSigns, hEquations⟩
  rcases hEquations with ⟨hRadiusU, _, _, _, _, _, hMassU, _, _, _⟩
  rcases hSigns p hpPoints with ⟨_, hNu, _, _⟩
  have hRadiusPos := hCentre.2.2.2.2 p hp
  have hMuEqAt := mu_eq_mass_ratio_on_domain hSourceOriginal hpPoints
  have hMuEqSlice : ∀ u ∈ D.uSlice p.2,
      mu F u p.2 = 2 * F.m u p.2 / F.r u p.2 := by
    intro u hu
    exact mu_eq_mass_ratio_on_domain hSourceOriginal hu
  have hMass := hMassU p hp
  have hRadius := hRadiusU p hpPoints
  have hScaledMass := hMass.const_mul 2
  have hQuotient := hScaledMass.div hRadius (ne_of_gt hRadiusPos)
  have hMuDerivative := hQuotient.congr hMuEqSlice hMuEqAt
  have hMuEqAt' : mu F p.1 p.2 = 2 * F.m p.1 p.2 / F.r p.1 p.2 :=
    mu_eq_mass_ratio_on_domain hSourceOriginal hpPoints
  have hDerivativeValue :
      (2 * ((1 - mu F p.1 p.2) * (F.zeta p.1 p.2) ^ 2 /
        (2 * F.nu p.1 p.2)) * F.r p.1 p.2 -
        2 * F.m p.1 p.2 * F.nu p.1 p.2) / (F.r p.1 p.2) ^ 2 =
      (1 - mu F p.1 p.2) * (F.zeta p.1 p.2) ^ 2 /
        (F.nu p.1 p.2 * F.r p.1 p.2) -
      mu F p.1 p.2 * F.nu p.1 p.2 / F.r p.1 p.2 := by
    rw [hMuEqAt']
    field_simp [ne_of_gt hRadiusPos, ne_of_lt hNu]
  rw [hDerivativeValue] at hMuDerivative
  exact hMuDerivative

theorem mu_vLaw_from_source_on_domain {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {p : Point}
    (hp : p ∈ D.offAxis) :
    HasDerivWithinAt (fun v => mu F p.1 v)
      ((1 - mu F p.1 p.2) * (F.theta p.1 p.2) ^ 2 /
        (F.lambda p.1 p.2 * F.r p.1 p.2) -
        mu F p.1 p.2 * F.lambda p.1 p.2 / F.r p.1 p.2)
      (D.vSlice p.1) p.2 := by
  have hpPoints : p ∈ D.points := hp.1
  have hSourceOriginal := hSource
  have hMuEqAt := mu_eq_mass_ratio_on_domain hSourceOriginal hpPoints
  have hMuEqSlice : ∀ v ∈ D.vSlice p.1,
      mu F p.1 v = 2 * F.m p.1 v / F.r p.1 v := by
    intro v hv
    exact mu_eq_mass_ratio_on_domain hSourceOriginal hv
  rcases hSource with ⟨_, hCentre, hSigns, hEquations⟩
  rcases hEquations with ⟨_, hRadiusV, _, _, _, _, _, hMassV, _, _⟩
  rcases hSigns p hpPoints with ⟨hLambda, _, _, _⟩
  have hRadiusPos := hCentre.2.2.2.2 p hp
  have hMass := hMassV p hp
  have hRadius := hRadiusV p hpPoints
  have hQuotient := (hMass.const_mul 2).div hRadius (ne_of_gt hRadiusPos)
  have hMuDerivative := hQuotient.congr hMuEqSlice hMuEqAt
  have hDerivativeValue :
      (2 * ((1 - mu F p.1 p.2) * (F.theta p.1 p.2) ^ 2 /
        (2 * F.lambda p.1 p.2)) * F.r p.1 p.2 -
        2 * F.m p.1 p.2 * F.lambda p.1 p.2) / (F.r p.1 p.2) ^ 2 =
      (1 - mu F p.1 p.2) * (F.theta p.1 p.2) ^ 2 /
        (F.lambda p.1 p.2 * F.r p.1 p.2) -
      mu F p.1 p.2 * F.lambda p.1 p.2 / F.r p.1 p.2 := by
    rw [hMuEqAt]
    field_simp [ne_of_gt hRadiusPos, ne_of_gt hLambda]
  rw [hDerivativeValue] at hMuDerivative
  exact hMuDerivative

theorem massRadialDerivative_eq_on_domain {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {p : Point}
    (hp : p ∈ D.offAxis) :
    radialDerivative D F F.m p.1 p.2 =
      (1 - mu F p.1 p.2) * (scalarRatio F p.1 p.2) ^ 2 / 2 := by
  have hpPoints : p ∈ D.points := hp.1
  have hpv : p.2 ∈ D.vSlice p.1 := hpPoints
  have hUnique := offAxis_vSlice_uniqueDiffOn hp
  rcases hSource with ⟨_, _, hSigns, hEquations⟩
  rcases hEquations with ⟨_, _, _, _, _, _, _, hMassV, _, _⟩
  rcases hSigns p hpPoints with ⟨hLambda, _, _, _⟩
  have hMassVAt := hMassV p hp
  have hDerivative := hMassVAt.derivWithin (hUnique p.2 hpv)
  change derivWithin (F.m p.1) (D.vSlice p.1) p.2 /
      F.lambda p.1 p.2 = _
  rw [hDerivative]
  dsimp [scalarRatio]
  field_simp [ne_of_gt hLambda]

end ExtensionPrinciple.Proofs
