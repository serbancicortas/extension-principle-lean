import ExtensionPrinciple.Proofs.CylinderChartContainment
import ExtensionPrinciple.Proofs.GeometryBoundaryCalculus
import ExtensionPrinciple.Proofs.ScalarNormalizedLapseCalculus

/-! Normalized outgoing lapse divided by the mass margin is increasing on an
actual radius-cylinder ray, latest TeX 994–999. The argument includes the
axis endpoint by continuity; no collar gap is needed. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The squared normalized lapse is controlled by the margin at the actual
radius boundary, everywhere in the corresponding cylinder ray. -/
theorem source_radiusCylinder_normalizedLapse_margin_bound
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    {p : Point} (hp : p ∈ Internal.cylinderPoints (originalTriangle ui) F C) :
    ((-F.nu p.1 p.2) / (-F.nu p.1 (C.boundary p.1))) ^ 2 /
        (1 - mu F p.1 p.2) ≤
      1 / (1 - mu F p.1 (C.boundary p.1)) := by
  rcases p with ⟨u, v⟩
  have hpQ : (u, v) ∈ (originalTriangle ui).points := hp.1
  have hCoords := (originalTriangle_mem_iff ui (u, v)).mp hpQ
  have hui : ui ≤ u := hCoords.1
  have huv : u ≤ v := hCoords.2.1
  have hu0 : u < 0 := hCoords.2.2.1
  have hv0 : v ≤ 0 := hCoords.2.2.2
  have huC : u ∈ Set.Icc C.a0 C.a1 := hp.2.1
  have hBoundary := hC.2.2 u huC
  have hBoundaryCoords :=
    (originalTriangle_offAxis_mem_iff ui (u, C.boundary u)).mp hBoundary.1
  have hBoundaryIcc : C.boundary u ∈ Set.Icc u 0 :=
    ⟨le_of_lt hBoundaryCoords.2.1, hBoundaryCoords.2.2⟩
  have hLabels := radiusCylinder_point_label_bounds hSource hC hp
  have hvBoundary : v ≤ C.boundary u := hLabels.2.1
  let J : Set ℝ := Set.Icc v (C.boundary u)
  have hSegmentSubset : J ⊆ Set.Icc u 0 := by
    intro x hx
    exact ⟨huv.trans hx.1, hx.2.trans hBoundaryIcc.2⟩
  have hPointsOnSegment : ∀ x ∈ J, (u, x) ∈ (originalTriangle ui).points := by
    intro x hx
    exact (originalTriangle_mem_iff ui (u, x)).mpr
      ⟨hui, huv.trans hx.1, hu0, hx.2.trans hBoundaryIcc.2⟩

  have hNuContinuous0 : ContinuousOn (F.nu u) (Set.Icc u 0) := by
    have hJoint := hSource.1.2.1.continuousOn
    refine hJoint.comp (continuousOn_const.prodMk continuousOn_id) ?_
    intro x hx
    exact (originalTriangle_mem_iff ui (u, x)).mpr
      ⟨hui, hx.1, hu0, hx.2⟩
  have hMuContinuous0 : ContinuousOn (fun x => mu F u x) (Set.Icc u 0) := by
    have hJoint := hSource.2.1.2.2.1
    refine hJoint.comp (continuousOn_const.prodMk continuousOn_id) ?_
    intro x hx
    exact (originalTriangle_mem_iff ui (u, x)).mpr
      ⟨hui, hx.1, hu0, hx.2⟩
  have hNuContinuous := hNuContinuous0.mono hSegmentSubset
  have hMuContinuous := hMuContinuous0.mono hSegmentSubset
  have hMarginContinuous : ContinuousOn (fun x => 1 - mu F u x) J :=
    continuousOn_const.sub hMuContinuous
  have hBoundaryNu : F.nu u (C.boundary u) < 0 :=
    (hSource.2.2.1 (u, C.boundary u) hBoundary.1.1).2.1
  have hBoundaryMargin : 0 < 1 - mu F u (C.boundary u) :=
    sub_pos.mpr ((hSource.2.2.1 (u, C.boundary u) hBoundary.1.1).2.2.2)
  let a : ℝ := F.nu u v / F.nu u (C.boundary u)
  let g : ℝ → ℝ := fun x =>
    (F.nu u x / F.nu u (C.boundary u)) / (1 - mu F u x)
  have hRatioContinuous : ContinuousOn
      (fun x => F.nu u x / F.nu u (C.boundary u)) J :=
    hNuContinuous.div_const (F.nu u (C.boundary u))
  have hGContinuous : ContinuousOn g J := by
    dsimp [g]
    refine hRatioContinuous.div hMarginContinuous ?_
    intro x hx
    exact ne_of_gt (sub_pos.mpr ((hSource.2.2.1 (u, x) (hPointsOnSegment x hx)).2.2.2))

  have hGDerivative : ∀ x ∈ Set.Ioo v (C.boundary u),
      HasDerivWithinAt g
        ((F.nu u x / F.nu u (C.boundary u)) * (F.theta u x) ^ 2 /
          (F.lambda u x * F.r u x * (1 - mu F u x)))
        (interior J) x := by
    intro x hx
    have hxJ : x ∈ J := ⟨hx.1.le, hx.2.le⟩
    have hUx : u < x := lt_of_le_of_lt huv hx.1
    have hx0 : x ≤ 0 := (le_of_lt hx.2).trans hBoundaryIcc.2
    have hpX : (u, x) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, x)).mpr ⟨hui, hUx, hx0⟩
    have hBoundaryPoints : (u, C.boundary u) ∈ (originalTriangle ui).points :=
      hBoundary.1.1
    have hLaw := normalizedNuMargin_vLaw_on_domain hSource hpX hBoundaryPoints
    have hSlice := originalTriangle_vSlice_eq_Icc ui u hui hu0
    rw [hSlice] at hLaw
    have hInteriorSubset : interior J ⊆ Set.Icc u 0 := by
      intro y hy
      have hyJ := interior_subset hy
      exact ⟨huv.trans hyJ.1, hyJ.2.trans hBoundaryIcc.2⟩
    have hRestrict := hLaw.mono hInteriorSubset
    simpa only [g] using hRestrict

  have hGMonotone : MonotoneOn g J := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (D := J) (f := g)
      (f' := fun x =>
        (F.nu u x / F.nu u (C.boundary u)) * (F.theta u x) ^ 2 /
          (F.lambda u x * F.r u x * (1 - mu F u x)))
      (convex_Icc v (C.boundary u)) hGContinuous ?_ ?_
    · intro x hx
      have hx' : x ∈ Set.Ioo v (C.boundary u) := by simpa [J, interior_Icc] using hx
      exact hGDerivative x hx'
    · intro x hx
      have hx' : x ∈ Set.Ioo v (C.boundary u) := by simpa [J, interior_Icc] using hx
      have hpX : (u, x) ∈ (originalTriangle ui).offAxis :=
        (originalTriangle_offAxis_mem_iff ui (u, x)).mpr
          ⟨hui, lt_of_le_of_lt huv hx'.1, (hx'.2.le.trans hBoundaryIcc.2)⟩
      have hSigns := hSource.2.2.1 (u, x) hpX.1
      have hRatioPos : 0 < F.nu u x / F.nu u (C.boundary u) :=
        div_pos_of_neg_of_neg hSigns.2.1 hBoundaryNu
      have hMarginPos : 0 < 1 - mu F u x := sub_pos.mpr hSigns.2.2.2
      have hDenPos : 0 < F.lambda u x * F.r u x * (1 - mu F u x) :=
        mul_pos (mul_pos hSigns.1 (hSource.2.1.2.2.2.2 (u, x) hpX)) hMarginPos
      exact div_nonneg
        (mul_nonneg hRatioPos.le (sq_nonneg (F.theta u x))) hDenPos.le

  have hNuAntitone := source_nu_outgoing_antitoneOn hSource hui hu0
  have hNuOrder := hNuAntitone ⟨huv, hv0⟩ hBoundaryIcc hvBoundary
  have hNumeratorOrder : -F.nu u v ≤ -F.nu u (C.boundary u) := by linarith
  have hBoundaryRho : 0 < -F.nu u (C.boundary u) := neg_pos.mpr hBoundaryNu
  have hA : 0 ≤ a := by
    dsimp [a]
    exact (div_pos_of_neg_of_neg (hSource.2.2.1 (u, v) hpQ).2.1 hBoundaryNu).le
  have hALeOne : a ≤ 1 := by
    rw [show a = (-F.nu u v) / (-F.nu u (C.boundary u)) by dsimp [a]; ring]
    exact (div_le_iff₀ hBoundaryRho).2
      (by simpa only [one_mul] using hNumeratorOrder)
  have hMarginStart : 0 < 1 - mu F u v :=
    sub_pos.mpr ((hSource.2.2.1 (u, v) hpQ).2.2.2)
  have hGCompare : a / (1 - mu F u v) ≤
      1 / (1 - mu F u (C.boundary u)) := by
    have hCompare := hGMonotone ⟨le_rfl, hvBoundary⟩
      ⟨hvBoundary, le_rfl⟩ hvBoundary
    simpa only [g, a, div_self (ne_of_lt hBoundaryNu)] using hCompare
  have hScaledSquare : a ^ 2 / (1 - mu F u v) ≤
      a / (1 - mu F u v) := by
    calc
      a ^ 2 / (1 - mu F u v) = a * (a / (1 - mu F u v)) := by
        field_simp [ne_of_gt hMarginStart]
      _ ≤ 1 * (a / (1 - mu F u v)) :=
        mul_le_mul_of_nonneg_right hALeOne
          (div_nonneg hA hMarginStart.le)
      _ = a / (1 - mu F u v) := one_mul _
  have hSquaredBound : a ^ 2 / (1 - mu F u v) ≤
      1 / (1 - mu F u (C.boundary u)) := hScaledSquare.trans hGCompare
  have hNegativeRatio :
      (-F.nu u v) / (-F.nu u (C.boundary u)) = a := by
    dsimp [a]
    ring
  calc
    ((-F.nu u v) / (-F.nu u (C.boundary u))) ^ 2 /
        (1 - mu F u v) = a ^ 2 / (1 - mu F u v) := by rw [hNegativeRatio]
    _ ≤ 1 / (1 - mu F u (C.boundary u)) := hSquaredBound

end ExtensionPrinciple.Proofs
