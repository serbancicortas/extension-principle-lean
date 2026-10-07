import ExtensionPrinciple.Proofs.GeometryRayBounds
import ExtensionPrinciple.Proofs.InitialGeometry
import ExtensionPrinciple.Proofs.GeometryBoundaryCalculus
import ExtensionPrinciple.Internal.Geometry

/-! P03 pointwise geometric bounds, latest TeX lines 422–432 and 455–484.
All constants are produced internally before the point quantifier. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_pointwiseGeometry {ui B : ℝ} {F : NullFields}
    (hData : Internal.OriginalData ui F) (hB : 0 ≤ B)
    (hBound : Internal.CompleteBlueshiftBound ui F B) :
    ∃ ℓ Λ κ : ℝ, Internal.PointwiseGeometry ui F ℓ Λ κ := by
  obtain ⟨κ0, hκ0, hInitial⟩ :=
    source_initial_oneMinusMu_uniform_lower_bound hData.1 hData.2.1
  let ℓ := (1 / 2 : ℝ) * Real.exp (-B)
  let Λ := (1 / 2 : ℝ)
  let κ := κ0 * Real.exp (-B)
  have hℓ : 0 < ℓ := mul_pos (by norm_num) (Real.exp_pos _)
  have hΛ : 0 < Λ := by norm_num [Λ]
  have hκ : 0 < κ := mul_pos hκ0 (Real.exp_pos _)
  have hLambdaInterior : Set.MapsTo (fun p : Point => F.lambda p.1 p.2)
      (strictTriangleInterior ui) (Set.Icc ℓ Λ) := by
    intro p hp
    have hLabels : p.2 ∈ (originalTriangle ui).initialLabels :=
      (originalTriangle_mem_iff ui (ui, p.2)).mpr
        ⟨le_rfl, (lt_trans hp.1 hp.2.1).le, hData.1, hp.2.2.le⟩
    have hGauge := (hData.2.2.1.2 p.2 hLabels).2
    have hRay := source_ray_lapse_exponential_bounds hData.2.1 hBound hB
      hp.1.le hp.2.1 hp.2.2
    simpa only [Set.mem_Icc, ℓ, Λ, hGauge] using hRay
  have hLambdaBounds : Set.MapsTo (fun p : Point => F.lambda p.1 p.2)
      (originalTriangle ui).points (Set.Icc ℓ Λ) :=
    originalTriangle_mapsTo_closed_of_interior hData.2.1.1.1.continuousOn
      isClosed_Icc hLambdaInterior
  have hMuInterior : Set.MapsTo (fun p : Point => 1 - mu F p.1 p.2)
      (strictTriangleInterior ui) (Set.Icc κ 1) := by
    intro p hp
    have hRay := source_ray_oneMinusMu_exponential_lower_bound hData.2.1
      hBound hB hp.1.le hp.2.1 hp.2.2
    have hInit := hInitial p.2 ⟨(lt_trans hp.1 hp.2.1).le, hp.2.2.le⟩
    have hStart : κ ≤ (1 - mu F ui p.2) * Real.exp (-B) :=
      mul_le_mul_of_nonneg_right hInit (Real.exp_pos _).le
    have hSigns := hData.2.1.2.2.1 p (strictTriangleInterior_subset_originalTriangle hp)
    exact ⟨hStart.trans hRay, sub_le_self _ hSigns.2.2.1⟩
  have hMuBounds : Set.MapsTo (fun p : Point => 1 - mu F p.1 p.2)
      (originalTriangle ui).points (Set.Icc κ 1) :=
    originalTriangle_mapsTo_closed_of_interior
      (continuousOn_const.sub hData.2.1.2.1.2.2.1) isClosed_Icc hMuInterior
  refine ⟨ℓ, Λ, κ, hℓ, hΛ, hκ, ?_, ?_⟩
  · intro p hp
    rcases (originalTriangle_mem_iff ui p).mp hp with ⟨hui, huv, hu0, hv0⟩
    have hAxis : (p.1, p.1) ∈ (originalTriangle ui).points :=
      (originalTriangle_mem_iff ui (p.1, p.1)).mpr ⟨hui, le_rfl, hu0, hu0.le⟩
    have hNu := source_negNu_ge_axisLambda hData.2.1 hui hu0 ⟨huv, hv0⟩
    exact ⟨(hLambdaBounds hp).1, (hLambdaBounds hp).2,
      (hMuBounds hp).1, (hMuBounds hp).2,
      (hLambdaBounds hAxis).1.trans hNu⟩
  · intro u hu
    have hCont := source_lambda_continuousOn_vSegment hData.2.1 hu.1 hu.2
    have hIntegrable : IntervalIntegrable (F.lambda u) volume u 0 :=
      hCont.intervalIntegrable_of_Icc hu.2.le
    have hLower : ∀ v ∈ Set.Icc u 0, ℓ ≤ F.lambda u v := by
      intro v hv
      exact (hLambdaBounds ((originalTriangle_mem_iff ui (u, v)).mpr
        ⟨hu.1, hv.1, hu.2, hv.2⟩)).1
    have hUpper : ∀ v ∈ Set.Icc u 0, F.lambda u v ≤ Λ := by
      intro v hv
      exact (hLambdaBounds ((originalTriangle_mem_iff ui (u, v)).mpr
        ⟨hu.1, hv.1, hu.2, hv.2⟩)).2
    have hLowerIntegral := intervalIntegral.integral_mono_on hu.2.le
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => ℓ) volume u 0)
      hIntegrable hLower
    have hUpperIntegral := intervalIntegral.integral_mono_on hu.2.le hIntegrable
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => Λ) volume u 0) hUpper
    rw [← radius_terminal_eq_integral_lambda hData.2.1 hu.1 hu.2] at hLowerIntegral hUpperIntegral
    simpa only [intervalIntegral.integral_const, sub_zero, zero_sub,
      smul_eq_mul, mul_comm] using And.intro hLowerIntegral hUpperIntegral

end ExtensionPrinciple.Proofs
