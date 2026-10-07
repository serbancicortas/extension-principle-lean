import ExtensionPrinciple.Proofs.IncomingThetaComparison
import ExtensionPrinciple.Proofs.ScalarRectangleMaximum

/-! P04 width bootstrap closure, latest TeX 665–680. The selected-ray bound is
conditional running-maximum data, to be supplied by the actual maximizer packet.
The rectangle estimate is proved internally using a fixed width scale. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem selectedRectangle_theta_bootstrap_closed
    {ui B ℓ Λ κ : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hGauge : InitialGauge ui (originalTriangle ui) F)
    (hBlueshift : Internal.CompleteBlueshiftBound ui F B) (hB : 0 ≤ B)
    (hGeometry : Internal.GeometryWitness ui F B ℓ Λ κ) (hui0 : ui < 0) :
    ∃ δ : ℝ, 0 < δ ∧ Λ*δ ≤ 1/4 ∧ ∀ u vstar M : ℝ,
      ui ≤ u → u < vstar → vstar ≤ 0 → 1 ≤ M →
      (∀ s ∈ Set.Icc ui u, |F.theta s vstar| ≤ M-1) →
      let η := δ * F.r u vstar / M
      ∀ s ∈ Set.Icc ui u, ∀ y ∈ Set.Icc (vstar-η) vstar,
        |F.theta s y-F.theta s vstar| ≤ M/4 := by
  obtain ⟨C,hC,hComparison⟩ := selectedWedge_theta_difference_bound
    hSource hGauge hBlueshift hB hGeometry hui0
  have hΛ := hGeometry.1.2.1
  let δ : ℝ := min (1/(4*Λ)) (1/(64*C))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδΛ : Λ*δ ≤ 1/4 := by
    have h := mul_le_mul_of_nonneg_left (min_le_left (1/(4*Λ)) (1/(64*C))) hΛ.le
    calc
      Λ*δ ≤ Λ*(1/(4*Λ)) := h
      _ = 1/4 := by field_simp [ne_of_gt hΛ]
  have hδC : C*δ ≤ 1/64 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (1/(4*Λ)) (1/(64*C))) hC.le
    calc
      C*δ ≤ C*(1/(64*C)) := h
      _ = 1/64 := by field_simp [ne_of_gt hC]
  refine ⟨δ,hδ,hδΛ,?_⟩
  intro u vstar M hui huvstar hvstar hM hSelected
  let R := F.r u vstar
  let η := δ*R/M
  let H := selectedRectangleMaximum F ui u vstar
  let J := M-1+M/4
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hpStar : (u,vstar) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (u,vstar)).mpr ⟨hui,huvstar,hvstar⟩
  have hR : 0 < R := hSource.2.1.2.2.2.2 _ hpStar
  have hη : 0 < η := div_pos (mul_pos hδ hR) hMpos
  have hWidth : Λ*η ≤ R/2 := by
    have hScale := mul_le_mul_of_nonneg_right hδΛ hR.le
    have hMscale := mul_le_mul_of_nonneg_left hM hR.le
    have hNumerator : Λ*δ*R ≤ (R/2)*M := by nlinarith only [hScale,hMscale,hR.le]
    dsimp [η]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hMpos).mpr
    simpa only [mul_assoc] using hNumerator
  have hRect := selectedRectangle_offAxis_geometry hSource hGeometry.1 hui huvstar hvstar hη.le hWidth
  have hCert := selectedRectangleMaximum_certified hSource hGeometry.1 hui huvstar hvstar hη.le hWidth
  have hIncoming := source_radius_incoming_strictAntiOn_domain hSource
    le_rfl hui huvstar.le hvstar (lt_of_lt_of_le huvstar hvstar)
  have hPointwise : ∀ w ∈ Set.Icc 0 η, H w ≤ 4*M →
      ∀ s ∈ Set.Icc ui u, ∀ y ∈ Set.Icc (vstar-w) vstar,
        |F.theta s y-F.theta s vstar| ≤ M/4 := by
    intro w hw hCap s hs y hy
    have hGlobalWidth : Λ*w ≤ R/2 :=
      (mul_le_mul_of_nonneg_left hw.2 hΛ.le).trans hWidth
    have hDom := selectedRectangleMaximum_dominates hSource hGeometry.1 hui huvstar hvstar hw.1 hGlobalWidth
    have hRowRadius : R ≤ F.r s vstar := hIncoming.antitoneOn hs ⟨hui,le_rfl⟩ hs.2
    have hDistance : 0 ≤ vstar-y := sub_nonneg.mpr hy.2
    have hDistanceWidth : vstar-y ≤ w := by linarith only [hy.1]
    have hRowWidth : Λ*(vstar-y) ≤ F.r s vstar/2 := by
      calc
        Λ*(vstar-y) ≤ Λ*w := mul_le_mul_of_nonneg_left hDistanceWidth hΛ.le
        _ ≤ R/2 := hGlobalWidth
        _ ≤ F.r s vstar/2 := div_le_div_of_nonneg_right hRowRadius (by norm_num)
    have hUiY : ui ≤ y := by linarith only [hui,hRect.1,hw.2,hy.1]
    have hTheta : ∀ t ∈ Set.Icc ui s, ∀ z ∈ Set.Icc y vstar, |F.theta t z| ≤ 4*M := by
      intro t ht z hz
      exact (hDom t ⟨ht.1,ht.2.trans hs.2⟩ z ⟨hy.1.trans hz.1,hz.2⟩).trans hCap
    have hComp := hComparison s vstar y (4*M) hs.1 (lt_of_le_of_lt hs.2 huvstar)
      hvstar hUiY hy.2 hRowWidth (by linarith only [hM]) hTheta
    have hNumerator : C*(4*M)^2*(vstar-y) ≤ C*(4*M)^2*η :=
      mul_le_mul_of_nonneg_left (hDistanceWidth.trans hw.2) (by positivity)
    have hQuotient := div_le_div₀ (by positivity : 0 ≤ C*(4*M)^2*η)
      hNumerator hR hRowRadius
    have hScale : C*(4*M)^2*η/R = 16*C*δ*M := by
      dsimp [η]
      field_simp [ne_of_gt hR,ne_of_gt hMpos]
      <;> ring
    have hFinalScale : 16*C*δ*M ≤ M/4 := by
      have h := mul_le_mul_of_nonneg_right hδC (by positivity : 0 ≤ 16*M)
      nlinarith only [h]
    exact hComp.trans (hQuotient.trans (hScale.le.trans hFinalScale))
  have hImprove : ∀ w ∈ Set.Icc 0 η, H w ≤ 4*M → H w ≤ J := by
    intro w hw hCap
    obtain ⟨s,hs,σ,hσ,hEq,hUpper⟩ := hCert.2 w hw
    have hProductNonneg : 0 ≤ w*σ := mul_nonneg hw.1 hσ.1
    have hProductUpper : w*σ ≤ w := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hσ.2 hw.1
    have hy : vstar-w*σ ∈ Set.Icc (vstar-w) vstar := ⟨by linarith only [hProductUpper],by linarith only [hProductNonneg]⟩
    have hDiff := hPointwise w hw hCap s hs _ hy
    change selectedRectangleMaximum F ui u vstar w ≤ J
    rw [hEq]
    calc
      |F.theta s (vstar-w*σ)| ≤ |F.theta s (vstar-w*σ)-F.theta s vstar| + |F.theta s vstar| :=
        by simpa only [sub_zero] using abs_sub_le (F.theta s (vstar-w*σ)) (F.theta s vstar) 0
      _ ≤ M/4+(M-1) := add_le_add hDiff (hSelected s hs)
      _ = J := by dsimp [J]; ring
  have hInitial : H 0 < 4*M := by
    obtain ⟨s,hs,σ,hσ,hEq,hUpper⟩ := hCert.2 0 ⟨le_rfl,hη.le⟩
    have hValue : H 0 ≤ M-1 := by
      change selectedRectangleMaximum F ui u vstar 0 ≤ M-1
      rw [hEq]
      simpa only [zero_mul,sub_zero] using hSelected s hs
    linarith only [hValue,hM]
  have hJL : J < 4*M := by dsimp [J]; linarith only [hM]
  have hClosure := continuous_width_strict_bootstrap hη.le hCert.1 hInitial hJL hImprove
  exact hPointwise η ⟨hη.le,le_rfl⟩ (hClosure η ⟨hη.le,le_rfl⟩).le

end ExtensionPrinciple.Proofs
