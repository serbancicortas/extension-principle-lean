import ExtensionPrinciple.Proofs.PointwiseGeometry

/-! The incoming-ray lapse comparison in P03, latest TeX 487–488.
The geometric certificate is an internally produced predecessor conclusion,
not an added premise of the frozen uniformGeometry proposition. -/
open MeasureTheory

noncomputable section
namespace ExtensionPrinciple.Proofs

theorem pointwiseGeometry_cylinder_ray_lapse_bound {ui ℓ Λ κ : ℝ}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    {u0 u : ℝ} (hu0 : u0 ∈ Set.Icc C.a0 C.a1)
    (hu : u ∈ Set.Icc u0 (min C.a1 (C.boundary u0))) :
    F.lambda u0 (C.boundary u0) / F.lambda u (C.boundary u0) ≤ Λ / ℓ := by
  have hp0 := (hC.2.2 u0 hu0).1.1
  have hp1 := (hC.2.2 C.a1 ⟨hC.1.le, le_rfl⟩).1.1
  have h0 := (originalTriangle_mem_iff ui (u0, C.boundary u0)).mp hp0
  have h1 := (originalTriangle_mem_iff ui (C.a1, C.boundary C.a1)).mp hp1
  have hp : (u, C.boundary u0) ∈ (originalTriangle ui).points := by
    apply (originalTriangle_mem_iff ui _).mpr
    exact ⟨h0.1.trans hu.1, hu.2.trans (min_le_right _ _),
      lt_of_le_of_lt (hu.2.trans (min_le_left _ _)) h1.2.2.1, h0.2.2.2⟩
  have hUpper := (hG.2.2.2.1 _ hp0).2.1
  have hLower := (hG.2.2.2.1 _ hp).1
  have hDen : 0 < F.lambda u (C.boundary u0) := hG.1.trans_le hLower
  apply (div_le_div_iff₀ hDen hG.1).mpr
  exact (mul_le_mul_of_nonneg_right hUpper hG.1.le).trans
    (mul_le_mul_of_nonneg_left hLower hG.2.1.le)

/-- The radius controls the outgoing label width, from the actual radial FTC
and the internally established lower lapse bound (TeX 501–502). -/
theorem pointwiseGeometry_cylinder_radial_width_bound {ui ℓ Λ κ : ℝ}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    {u : ℝ} (hu : u ∈ Set.Icc C.a0 C.a1) :
    ℓ * (C.boundary u - u) ≤ C.radius := by
  have hAt := hC.2.2 u hu
  have hp := (originalTriangle_mem_iff ui (u, C.boundary u)).mp hAt.1.1
  have hCont := source_lambda_continuousOn_vSegment hSource hp.1 hp.2.2.1
  have hIntegrable : IntervalIntegrable (F.lambda u)
      MeasureTheory.volume u (C.boundary u) :=
    (hCont.mono (fun v hv => ⟨hv.1, hv.2.trans hp.2.2.2⟩)).intervalIntegrable_of_Icc hp.2.1
  have hLower : ∀ v ∈ Set.Icc u (C.boundary u), ℓ ≤ F.lambda u v := by
    intro v hv
    exact (hG.2.2.2.1 _ ((originalTriangle_mem_iff ui (u, v)).mpr
      ⟨hp.1, hv.1, hp.2.2.1, hv.2.trans hp.2.2.2⟩)).1
  have hBound := intervalIntegral.integral_mono_on hp.2.1
    (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ => ℓ) MeasureTheory.volume u (C.boundary u)) hIntegrable hLower
  rw [← radius_eq_integral_lambda_from_axis hSource hp.1 hp.2.2.1 hp.2.1 hp.2.2.2,
    hAt.2] at hBound
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hBound

end ExtensionPrinciple.Proofs
