import ExtensionPrinciple.StatementInterface

/-! Canonical positive-root recovery from the untrapped source signs,
latest TeX 86–98 and 1946–1951. No independent regularity premise for Ω is
used. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

private theorem omega_positive_and_square_of_untrappedSigns
    {D : TriangleDomain} {F : NullFields}
    (hSigns : UntrappedSigns D F) {p : Point} (hp : p ∈ D.points) :
    0 < omega F p.1 p.2 ∧
      (omega F p.1 p.2)^2 = omegaSquared F p.1 p.2 := by
  obtain ⟨hLambda, hNu, _, hMu⟩ := hSigns p hp
  have hDen : 0 < 1 - mu F p.1 p.2 := sub_pos.mpr hMu
  have hNum : 0 < -4 * F.nu p.1 p.2 * F.lambda p.1 p.2 := by
    have hPositive : 0 < 4 * (-F.nu p.1 p.2) * F.lambda p.1 p.2 :=
      mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) (neg_pos.mpr hNu)) hLambda
    calc
      0 < 4 * (-F.nu p.1 p.2) * F.lambda p.1 p.2 := hPositive
      _ = -4 * F.nu p.1 p.2 * F.lambda p.1 p.2 := by ring
  have hOmegaSquared : 0 < omegaSquared F p.1 p.2 := by
    dsimp [omegaSquared]
    exact div_pos hNum hDen
  constructor
  · dsimp [omega]
    exact Real.sqrt_pos.mpr hOmegaSquared
  · dsimp [omega]
    exact Real.sq_sqrt hOmegaSquared.le

/-- The canonical conformal factor is compatible with the source signs and
mass normalization throughout the actual domain, including its regular axis. -/
theorem conformalCompatibility_of_untrappedSigns
    {D : TriangleDomain} {F : NullFields}
    (hSigns : UntrappedSigns D F) : ConformalCompatibility D F := by
  constructor
  · intro p hp
    exact omega_positive_and_square_of_untrappedSigns hSigns hp
  · intro p hp
    have hSignsAt := hSigns p hp.1
    obtain ⟨hLambda, hNu, _, hMu⟩ := hSignsAt
    have hDen : 0 < 1 - mu F p.1 p.2 := sub_pos.mpr hMu
    have hNum : 0 < -4 * F.nu p.1 p.2 * F.lambda p.1 p.2 := by
      have hPositive : 0 < 4 * (-F.nu p.1 p.2) * F.lambda p.1 p.2 :=
        mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) (neg_pos.mpr hNu)) hLambda
      calc
        0 < 4 * (-F.nu p.1 p.2) * F.lambda p.1 p.2 := hPositive
        _ = -4 * F.nu p.1 p.2 * F.lambda p.1 p.2 := by ring
    have hOmegaSq : (omega F p.1 p.2)^2 =
        (-4 * F.nu p.1 p.2 * F.lambda p.1 p.2) /
          (1 - mu F p.1 p.2) := by
      simpa only [omegaSquared] using
        (omega_positive_and_square_of_untrappedSigns hSigns hp.1).2
    rw [hOmegaSq]
    field_simp [ne_of_gt hNum, ne_of_gt hDen, ne_of_lt hNu, ne_of_gt hLambda]
    <;> ring

end ExtensionPrinciple.Proofs
