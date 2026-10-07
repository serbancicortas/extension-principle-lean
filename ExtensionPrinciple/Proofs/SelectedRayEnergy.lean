import ExtensionPrinciple.Proofs.SelectedRayBlueshift

/-! P04 weighted selected-ray energy identity, latest TeX 555–565.
The density equals r |φ_u|²/(-ν) by the explicit scalar equation.
No weighted-energy estimate is an additional source assumption. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

private def selectedEnergyDensity (F : NullFields) (u v : ℝ) : ℝ :=
  -(F.zeta u v)^2 / (F.nu u v * F.r u v)

/-- Integrated mass-ratio identity on any actual finite selected-ray segment. -/
theorem selectedRay_energy_integral_identity {ui u v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (huv : u < v) (hv0 : v ≤ 0) :
    (∫ s in ui..u, -(F.zeta s v)^2 / (F.nu s v * F.r s v)) =
      Real.log (1 - mu F u v) - Real.log (1 - mu F ui v) +
        ∫ s in ui..u, blueshiftDensity F s v := by
  let Q := originalTriangle ui
  let I := Set.Icc ui u
  have hPoints : ∀ s ∈ I, (s, v) ∈ Q.points := by
    intro s hs
    exact (originalTriangle_mem_iff ui (s, v)).mpr
      ⟨hs.1, (lt_of_le_of_lt hs.2 huv).le,
        lt_of_lt_of_le (lt_of_le_of_lt hs.2 huv) hv0, hv0⟩
  have hOff : ∀ s ∈ I, (s, v) ∈ Q.offAxis := by
    intro s hs
    exact ⟨hPoints s hs, lt_of_le_of_lt hs.2 huv⟩
  have hSlice : I ⊆ Q.uSlice v := by
    intro s hs
    exact hPoints s hs
  have hMu : ContinuousOn (fun s => mu F s v) I :=
    hSource.2.1.2.2.1.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  have hLog : ContinuousOn (fun s => Real.log (1 - mu F s v)) I := by
    refine (continuousOn_const.sub hMu).log ?_
    intro s hs
    exact ne_of_gt (sub_pos.mpr (hSource.2.2.1 (s, v) (hPoints s hs)).2.2.2)
  have hNu : ContinuousOn (fun s => F.nu s v) I :=
    hSource.1.2.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  have hZeta : ContinuousOn (fun s => F.zeta s v) I :=
    hSource.1.2.2.2.2.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  have hR : ContinuousOn (fun s => F.r s v) I :=
    hSource.2.1.1.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  have hEnergy : ContinuousOn (fun s => selectedEnergyDensity F s v) I := by
    refine (hZeta.pow 2).neg.div (hNu.mul hR) ?_
    intro s hs
    exact ne_of_lt (mul_neg_of_neg_of_pos
      (hSource.2.2.1 (s, v) (hPoints s hs)).2.1
      (hSource.2.1.2.2.2.2 (s, v) (hOff s hs)))
  have hDensity : ContinuousOn (fun s => blueshiftDensity F s v) I :=
    (source_blueshiftDensity_continuousOn_offAxis hSource).comp
      (continuousOn_id.prodMk continuousOn_const) hOff
  have hLaw : HasULaw Q (fun x y => Real.log (1 - mu F x y))
      (fun x y => selectedEnergyDensity F x y - blueshiftDensity F x y) Q.offAxis := by
    intro p hp
    have h := log_oneMinusMu_uLaw_on_domain hSource hp
    convert h using 1
    dsimp [selectedEnergyDensity, blueshiftDensity]
    ring
  have hFTC := intervalIntegral_of_hasULaw (D := Q)
    (f := fun x y => Real.log (1 - mu F x y))
    (rhs := fun x y => selectedEnergyDensity F x y - blueshiftDensity F x y)
    (S := Q.offAxis) hui hSlice hOff hLog (hEnergy.sub hDensity) hLaw
  have hEI : IntervalIntegrable (fun s => selectedEnergyDensity F s v) volume ui u :=
    hEnergy.intervalIntegrable_of_Icc hui
  have hDI : IntervalIntegrable (fun s => blueshiftDensity F s v) volume ui u :=
    hDensity.intervalIntegrable_of_Icc hui
  rw [intervalIntegral.integral_sub hEI hDI] at hFTC
  change (∫ s in ui..u, selectedEnergyDensity F s v) = _
  linarith

/-- Uniform weighted-energy bound on all selected rays, including v=0. -/
theorem selectedRay_energy_integral_bound {ui u v B ℓ Λ κ : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hBlueshift : Internal.CompleteBlueshiftBound ui F B) (hB : 0 ≤ B)
    (hGeometry : Internal.GeometryWitness ui F B ℓ Λ κ)
    (hui : ui ≤ u) (huv : u < v) (hv0 : v ≤ 0) :
    (∫ s in ui..u, -(F.zeta s v)^2 / (F.nu s v * F.r s v)) ≤
      B + Real.log (1 / κ) := by
  have hp : (u, v) ∈ (originalTriangle ui).points :=
    (originalTriangle_mem_iff ui (u, v)).mpr
      ⟨hui, huv.le, lt_of_lt_of_le huv hv0, hv0⟩
  have hpInitial : (ui, v) ∈ (originalTriangle ui).points :=
    (originalTriangle_mem_iff ui (ui, v)).mpr
      ⟨le_rfl, (lt_of_le_of_lt hui huv).le,
        lt_of_lt_of_le (lt_of_le_of_lt hui huv) hv0, hv0⟩
  have hEndPos := sub_pos.mpr (hSource.2.2.1 (u, v) hp).2.2.2
  have hEndLe : 1 - mu F u v ≤ 1 := by
    linarith [(hSource.2.2.1 (u, v) hp).2.2.1]
  have hLogEnd : Real.log (1 - mu F u v) ≤ 0 := by
    simpa using Real.log_le_log hEndPos hEndLe
  have hκ : 0 < κ := hGeometry.1.2.2.1
  have hInitialLower : κ ≤ 1 - mu F ui v :=
    (hGeometry.1.2.2.2.1 _ hpInitial).2.2.1
  have hLogInitial : Real.log κ ≤ Real.log (1 - mu F ui v) :=
    Real.log_le_log hκ hInitialLower
  have hDensity := selectedRay_blueshift_subsegment_integral_bound
    hSource hBlueshift hB hGeometry.2.1 hui huv hv0
  rw [selectedRay_energy_integral_identity hSource hui huv hv0]
  have hLogInv : Real.log (1 / κ) = -Real.log κ := by
    simp [one_div, Real.log_inv]
  rw [hLogInv]
  linarith [hDensity.2]

end ExtensionPrinciple.Proofs
