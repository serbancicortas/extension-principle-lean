import ExtensionPrinciple.Proofs.IncomingRadiusWeights

/-! Critical weighted scalar integral on an actual selected incoming segment.
Source: latest TeX lines 638–649. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

private def selectedScalarAbsDensity (F : NullFields) (u v : ℝ) : ℝ :=
  |F.zeta u v| / (F.r u v)^2

private def selectedScalarEnergyDensity (F : NullFields) (u v : ℝ) : ℝ :=
  -(F.zeta u v)^2 / (F.nu u v * F.r u v)

private def selectedInverseCubeDensity (F : NullFields) (u v : ℝ) : ℝ :=
  -F.nu u v / (F.r u v)^3

/-- Weighted Young's inequality with the endpoint radius as the balancing scale. -/
private theorem selectedScalarDensity_weighted_young
    {z ν r R : ℝ} (hν : ν < 0) (hr : 0 < r) (hR : 0 < R) :
    |z| / r^2 ≤ (1 / (2 * R)) * (-(z^2) / (ν * r)) +
      (R / 2) * (-ν / r^3) := by
  let A : ℝ := |z| / r^2
  let E : ℝ := -z^2 / (ν * r)
  let I : ℝ := -ν / r^3
  have hSquare : 0 ≤ (|z| * r - (-ν) * R)^2 := sq_nonneg _
  have hDen : 0 < (-ν) * r^3 * R :=
    mul_pos (mul_pos (neg_pos.mpr hν) (pow_pos hr 3)) hR
  have hIdentity : (E / R + R * I - 2 * A) * ((-ν) * r^3 * R) =
      (|z| * r - (-ν) * R)^2 := by
    dsimp [A, E, I]
    field_simp [ne_of_lt hν, ne_of_gt hr, ne_of_gt hR]
    nlinarith [sq_abs z]
  have hGapMul : 0 ≤ (E / R + R * I - 2 * A) * ((-ν) * r^3 * R) := by
    rw [hIdentity]
    exact hSquare
  have hGap : 0 ≤ E / R + R * I - 2 * A :=
    (mul_nonneg_iff_of_pos_right hDen).mp hGapMul
  have hExpanded : 2 * A ≤ E / R + R * I := by linarith
  have hWeightIdentity : E / R + R * I =
      2 * ((1 / (2 * R)) * E + (R / 2) * I) := by
    field_simp [ne_of_gt hR]
  rw [hWeightIdentity] at hExpanded
  dsimp [A, E, I] at hExpanded ⊢
  nlinarith

/-- The weighted scalar trace is controlled by the selected-ray energy and the
exact incoming inverse-cube primitive. No weighted estimate is assumed. -/
theorem selectedRay_weighted_scalar_integral_bound
    {ui u v B ℓ Λ κ : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hBlueshift : Internal.CompleteBlueshiftBound ui F B) (hB : 0 ≤ B)
    (hGeometry : Internal.GeometryWitness ui F B ℓ Λ κ)
    (hui : ui ≤ u) (huv : u < v) (hv0 : v ≤ 0) :
    (∫ s in ui..u, |F.zeta s v| / (F.r s v)^2) ≤
      ((B + Real.log (1 / κ)) / 2 + 1 / 4) / F.r u v := by
  let Icc := Set.Icc ui u
  let R : ℝ := F.r u v
  have hPoint : (u, v) ∈ (originalTriangle ui).points :=
    (originalTriangle_mem_iff ui (u, v)).mpr
      ⟨hui, huv.le, lt_of_lt_of_le huv hv0, hv0⟩
  have hOff : ∀ s ∈ Icc, (s, v) ∈ (originalTriangle ui).offAxis := by
    intro s hs
    exact (originalTriangle_offAxis_mem_iff ui (s, v)).mpr
      ⟨hs.1, lt_of_le_of_lt hs.2 huv, hv0⟩
  have hRPos : 0 < R := by
    dsimp [R]
    exact hSource.2.1.2.2.2.2 (u, v) (hOff u ⟨hui, le_rfl⟩)
  have hRAll : ∀ s ∈ Icc, 0 < F.r s v := by
    intro s hs
    exact hSource.2.1.2.2.2.2 (s, v) (hOff s hs)
  have hNuAll : ∀ s ∈ Icc, F.nu s v < 0 := by
    intro s hs
    exact (hSource.2.2.1 (s, v) (hOff s hs).1).2.1
  have hZeta : ContinuousOn (fun s => F.zeta s v) Icc :=
    hSource.1.2.2.2.2.continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) (fun s hs => (hOff s hs).1)
  have hRadius : ContinuousOn (fun s => F.r s v) Icc :=
    hSource.2.1.1.comp
      (continuousOn_id.prodMk continuousOn_const) (fun s hs => (hOff s hs).1)
  have hNu : ContinuousOn (fun s => F.nu s v) Icc :=
    hSource.1.2.1.continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) (fun s hs => (hOff s hs).1)
  have hAbsContinuous : ContinuousOn (fun s => selectedScalarAbsDensity F s v) Icc := by
    unfold selectedScalarAbsDensity
    exact hZeta.abs.div (hRadius.pow 2) (fun s hs => pow_ne_zero 2 (ne_of_gt (hRAll s hs)))
  have hEnergyContinuous : ContinuousOn (fun s => selectedScalarEnergyDensity F s v) Icc := by
    unfold selectedScalarEnergyDensity
    refine (hZeta.pow 2).neg.div (hNu.mul hRadius) ?_
    intro s hs
    exact ne_of_lt (mul_neg_of_neg_of_pos (hNuAll s hs) (hRAll s hs))
  have hInverseContinuous : ContinuousOn (fun s => selectedInverseCubeDensity F s v) Icc := by
    unfold selectedInverseCubeDensity
    exact hNu.neg.div (hRadius.pow 3)
      (fun s hs => pow_ne_zero 3 (ne_of_gt (hRAll s hs)))
  have hAbsIntegrable : IntervalIntegrable
      (fun s => selectedScalarAbsDensity F s v) volume ui u :=
    hAbsContinuous.intervalIntegrable_of_Icc hui
  have hEnergyIntegrable : IntervalIntegrable
      (fun s => selectedScalarEnergyDensity F s v) volume ui u :=
    hEnergyContinuous.intervalIntegrable_of_Icc hui
  have hInverseIntegrable : IntervalIntegrable
      (fun s => selectedInverseCubeDensity F s v) volume ui u :=
    hInverseContinuous.intervalIntegrable_of_Icc hui
  let weighted : ℝ → ℝ := fun s =>
    (1 / (2 * R)) * selectedScalarEnergyDensity F s v +
      (R / 2) * selectedInverseCubeDensity F s v
  have hWeightedContinuous : ContinuousOn weighted Icc := by
    unfold weighted
    exact (continuousOn_const.mul hEnergyContinuous).add
      (continuousOn_const.mul hInverseContinuous)
  have hWeightedIntegrable : IntervalIntegrable weighted volume ui u :=
    hWeightedContinuous.intervalIntegrable_of_Icc hui
  have hYoung : ∀ s ∈ Icc,
      selectedScalarAbsDensity F s v ≤ weighted s := by
    intro s hs
    exact selectedScalarDensity_weighted_young (hNuAll s hs) (hRAll s hs) hRPos
  have hIntegralYoung := intervalIntegral.integral_mono_on hui
    hAbsIntegrable hWeightedIntegrable hYoung
  have hIntegralYoung' :
      (∫ s in ui..u, |F.zeta s v| / (F.r s v)^2) ≤
        ∫ s in ui..u, weighted s := by
    simpa [selectedScalarAbsDensity] using hIntegralYoung
  have hEnergyBound := selectedRay_energy_integral_bound
    hSource hBlueshift hB hGeometry hui huv hv0
  have hInverseEq := selectedRay_inverse_cube_integral hSource hui huv hv0
  have hInitialRadiusPos : 0 < F.r ui v := by
    exact hSource.2.1.2.2.2.2 (ui, v) (hOff ui ⟨le_rfl, hui⟩)
  have hInverseBound :
      (∫ s in ui..u, selectedInverseCubeDensity F s v) ≤
        (1 / 2 : ℝ) * (R⁻¹)^2 := by
    rw [show (∫ s in ui..u, selectedInverseCubeDensity F s v) =
      ∫ s in ui..u, -F.nu s v / F.r s v ^ 3 by rfl]
    rw [hInverseEq]
    dsimp [R]
    nlinarith [sq_nonneg ((F.r ui v)⁻¹)]
  have hWeightedIntegralEq :
      (∫ s in ui..u, weighted s) =
        (1 / (2 * R)) * (∫ s in ui..u, selectedScalarEnergyDensity F s v) +
          (R / 2) * (∫ s in ui..u, selectedInverseCubeDensity F s v) := by
    unfold weighted
    rw [intervalIntegral.integral_add
        (hEnergyIntegrable.const_mul (1 / (2 * R)))
        (hInverseIntegrable.const_mul (R / 2)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hEnergyContribution :
      (1 / (2 * R)) * (∫ s in ui..u, selectedScalarEnergyDensity F s v) ≤
        (1 / (2 * R)) * (B + Real.log (1 / κ)) :=
    mul_le_mul_of_nonneg_left hEnergyBound (by positivity)
  have hInverseContribution :
      (R / 2) * (∫ s in ui..u, selectedInverseCubeDensity F s v) ≤
        1 / (4 * R) := by
    calc
      (R / 2) * (∫ s in ui..u, selectedInverseCubeDensity F s v) ≤
          (R / 2) * ((1 / 2 : ℝ) * (R⁻¹)^2) :=
        mul_le_mul_of_nonneg_left hInverseBound (by positivity)
      _ = 1 / (4 * R) := by field_simp [ne_of_gt hRPos]; ring
  have hWeightedFinal :
      (∫ s in ui..u, weighted s) ≤
        (1 / (2 * R)) * (B + Real.log (1 / κ)) + 1 / (4 * R) := by
    rw [hWeightedIntegralEq]
    exact add_le_add hEnergyContribution hInverseContribution
  have hFinal := hIntegralYoung'.trans hWeightedFinal
  calc
    (∫ s in ui..u, |F.zeta s v| / (F.r s v)^2) ≤
        (1 / (2 * R)) * (B + Real.log (1 / κ)) + 1 / (4 * R) := hFinal
    _ = ((B + Real.log (1 / κ)) / 2 + 1 / 4) / F.r u v := by
      dsimp [R]
      field_simp [ne_of_gt hRPos]
      <;> ring

end ExtensionPrinciple.Proofs
