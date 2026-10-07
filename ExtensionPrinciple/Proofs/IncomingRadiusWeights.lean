import ExtensionPrinciple.Proofs.SelectedRayEnergy

/-! Exact incoming radius-weight primitives used in P04.
Latest source TeX 611–617 and 645–649. RadiusU is consumed as an explicit
SourceSolution law; no radius-weight estimate is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

/-- Exact primitive on every actual selected incoming segment, including v=0. -/
theorem selectedRay_inverse_square_integral {ui u v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (huv : u < v) (hv0 : v ≤ 0) :
    (∫ s in ui..u, -F.nu s v / F.r s v ^ 2) = (F.r u v)⁻¹ - (F.r ui v)⁻¹ := by
  let Q := originalTriangle ui
  have hPoints : ∀ s ∈ Set.Icc ui u, (s, v) ∈ Q.points := by
    intro s hs
    exact (originalTriangle_mem_iff ui (s, v)).mpr
      ⟨hs.1, (lt_of_le_of_lt hs.2 huv).le,
        lt_of_lt_of_le (lt_of_le_of_lt hs.2 huv) hv0, hv0⟩
  have hOff : ∀ s ∈ Set.Icc ui u, (s, v) ∈ Q.offAxis := by
    intro s hs
    exact ⟨hPoints s hs, lt_of_le_of_lt hs.2 huv⟩
  have hR : ContinuousOn (fun s => F.r s v) (Set.Icc ui u) :=
    hSource.2.1.1.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  have hNu : ContinuousOn (fun s => F.nu s v) (Set.Icc ui u) :=
    hSource.1.2.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  have hNonzero : ∀ s ∈ Set.Icc ui u, F.r s v ≠ 0 := by
    intro s hs
    exact ne_of_gt (hSource.2.1.2.2.2.2 (s, v) (hOff s hs))
  have hIntegrand : ContinuousOn (fun s => -F.nu s v / F.r s v ^ 2) (Set.Icc ui u) :=
    hNu.neg.div (hR.pow 2) (fun s hs => pow_ne_zero 2 (hNonzero s hs))
  have hPrimitive : ContinuousOn (fun s => (F.r s v)⁻¹) (Set.Icc ui u) := by
    exact hR.inv₀ hNonzero
  have hDerivative : ∀ s ∈ Set.Ioo ui u,
      HasDerivAt (fun s => (F.r s v)⁻¹) (-F.nu s v / F.r s v ^ 2) s := by
    intro s hs
    have hp := hOff s ⟨hs.1.le, hs.2.le⟩
    have hr := hSource.2.1.2.2.2.2 (s, v) hp
    have hNhds : Q.uSlice v ∈ 𝓝 s :=
      Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2)
        (fun t ht => hPoints t ⟨ht.1.le, ht.2.le⟩)
    have hd := (hSource.2.2.2.1 (s, v) hp.1).inv (ne_of_gt hr)
    exact hd.hasDerivAt hNhds
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hui hPrimitive hDerivative (hIntegrand.intervalIntegrable_of_Icc hui)
  exact hFTC

/-- Exact primitive on every actual selected incoming segment, including v=0. -/
theorem selectedRay_inverse_cube_integral {ui u v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (huv : u < v) (hv0 : v ≤ 0) :
    (∫ s in ui..u, -F.nu s v / F.r s v ^ 3) = (1 / 2 : ℝ) * ((F.r u v)⁻¹ ^ 2 - (F.r ui v)⁻¹ ^ 2) := by
  let Q := originalTriangle ui
  have hPoints : ∀ s ∈ Set.Icc ui u, (s, v) ∈ Q.points := by
    intro s hs
    exact (originalTriangle_mem_iff ui (s, v)).mpr
      ⟨hs.1, (lt_of_le_of_lt hs.2 huv).le,
        lt_of_lt_of_le (lt_of_le_of_lt hs.2 huv) hv0, hv0⟩
  have hOff : ∀ s ∈ Set.Icc ui u, (s, v) ∈ Q.offAxis := by
    intro s hs
    exact ⟨hPoints s hs, lt_of_le_of_lt hs.2 huv⟩
  have hR : ContinuousOn (fun s => F.r s v) (Set.Icc ui u) :=
    hSource.2.1.1.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  have hNu : ContinuousOn (fun s => F.nu s v) (Set.Icc ui u) :=
    hSource.1.2.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  have hNonzero : ∀ s ∈ Set.Icc ui u, F.r s v ≠ 0 := by
    intro s hs
    exact ne_of_gt (hSource.2.1.2.2.2.2 (s, v) (hOff s hs))
  have hIntegrand : ContinuousOn (fun s => -F.nu s v / F.r s v ^ 3) (Set.Icc ui u) :=
    hNu.neg.div (hR.pow 3) (fun s hs => pow_ne_zero 3 (hNonzero s hs))
  have hPrimitive : ContinuousOn (fun s => (1 / 2 : ℝ) * ((F.r s v)⁻¹)^2) (Set.Icc ui u) := by
    exact continuousOn_const.mul ((hR.inv₀ hNonzero).pow 2)
  have hDerivative : ∀ s ∈ Set.Ioo ui u,
      HasDerivAt (fun s => (1 / 2 : ℝ) * ((F.r s v)⁻¹)^2) (-F.nu s v / F.r s v ^ 3) s := by
    intro s hs
    have hp := hOff s ⟨hs.1.le, hs.2.le⟩
    have hr := hSource.2.1.2.2.2.2 (s, v) hp
    have hNhds : Q.uSlice v ∈ 𝓝 s :=
      Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2)
        (fun t ht => hPoints t ⟨ht.1.le, ht.2.le⟩)
    have hd := ((hSource.2.2.2.1 (s, v) hp.1).inv (ne_of_gt hr)).pow 2
    have hd2 := hd.const_mul (1 / 2 : ℝ)
    have hValue : (1 / 2 : ℝ) * (2 * (F.r s v)⁻¹ ^ (2 - 1) * (-F.nu s v / F.r s v ^ 2)) = -F.nu s v / F.r s v ^ 3 := by
      norm_num
      field_simp [ne_of_gt hr]
    change HasDerivWithinAt (fun t => (1 / 2 : ℝ) * ((F.r t v)⁻¹)^2)
      ((1 / 2 : ℝ) * (2 * (F.r s v)⁻¹ ^ (2 - 1) * (-F.nu s v / F.r s v ^ 2)))
      (Q.uSlice v) s at hd2
    rw [hValue] at hd2
    exact hd2.hasDerivAt hNhds
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hui hPrimitive hDerivative (hIntegrand.intervalIntegrable_of_Icc hui)
  simpa only [mul_sub] using hFTC

end ExtensionPrinciple.Proofs
