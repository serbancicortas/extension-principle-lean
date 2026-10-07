import ExtensionPrinciple.Proofs.ScalarThetaBounds
import ExtensionPrinciple.Proofs.ScalarAlphaFTC
import ExtensionPrinciple.Internal.ScalarBounds

/-! P05 uniform scalar consumer, sole source TeX700–709.
BV (4.10a) is an explicit input. All scalar estimates are proved internally. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

private theorem initial_endpoint_bound_of_continuity
    {a b C : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hBound : ∀ x ∈ Set.Ioc a b, |f x| ≤ C) : |f a| ≤ C := by
  have hClosure : a ∈ closure (Set.Ioc a b) := by
    rw [closure_Ioc hab.ne]
    exact ⟨le_rfl, hab.le⟩
  letI : NeBot (𝓝[Set.Ioc a b] a) :=
    mem_closure_iff_nhdsWithin_neBot.mp hClosure
  have hLim := ((hf.abs a ⟨le_rfl, hab.le⟩).mono Set.Ioc_subset_Icc_self).tendsto
  apply le_of_tendsto hLim
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact hBound x hx

/-- The P04 theta estimate and P03 positive lambda lower bound give T control. -/
theorem source_scalarRatio_uniform_bound
    {ui B ℓ Λ κ : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hGauge : InitialGauge ui (originalTriangle ui) F)
    (hBlueshift : Internal.CompleteBlueshiftBound ui F B) (hB : 0 ≤ B)
    (hGeometry : Internal.GeometryWitness ui F B ℓ Λ κ) (hui0 : ui < 0) :
    ∃ CT : ℝ, 0 < CT ∧ ∀ p ∈ (originalTriangle ui).points,
      |scalarRatio F p.1 p.2| ≤ CT := by
  obtain ⟨K,hK,hTheta⟩ := source_theta_uniform_bound
    hSource hGauge hBlueshift hB hGeometry hui0
  have hℓ := hGeometry.1.1
  refine ⟨K/ℓ, div_pos hK hℓ, ?_⟩
  intro p hp
  have hLambda := (hSource.2.2.1 p hp).1
  have hLower := (hGeometry.1.2.2.2.1 p hp).1
  dsimp [scalarRatio]
  rw [abs_div, abs_of_pos hLambda]
  exact div_le_div₀ hK.le (hTheta p hp) hℓ hLower

/-- The alpha-ratio bound on an actual off-axis ray consumes the imported law. -/
private theorem alphaRatio_offAxis_bound
    {ui u v B CT A0 : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hBlueshift : Internal.CompleteBlueshiftBound ui F B) (hB : 0 ≤ B)
    (hTerminal : Internal.LimitingConeBlueshiftBound ui F B)
    (hBV410 : AlphaRatioULaw (originalTriangle ui) F)
    (hT : ∀ p ∈ (originalTriangle ui).points, |scalarRatio F p.1 p.2| ≤ CT)
    (hCT : 0 ≤ CT) (hInitial : ∀ v ∈ Set.Icc ui 0, |alphaRatio F ui v| ≤ A0)
    (hui : ui ≤ u) (huv : u < v) (hv0 : v ≤ 0) :
    |alphaRatio F u v| ≤ A0 + CT*B := by
  have hPoints : ∀ s ∈ Set.Icc ui u, (s,v) ∈ (originalTriangle ui).points := by
    intro s hs
    exact (originalTriangle_mem_iff ui (s,v)).mpr
      ⟨hs.1, hs.2.trans huv.le, lt_of_le_of_lt hs.2 (huv.trans_le hv0), hv0⟩
  have hOff : ∀ s ∈ Set.Icc ui u, (s,v) ∈ (originalTriangle ui).offAxis := by
    intro s hs
    exact ⟨hPoints s hs, lt_of_le_of_lt hs.2 huv⟩
  have hDCont : ContinuousOn (fun s => blueshiftDensity F s v) (Set.Icc ui u) :=
    (source_blueshiftDensity_continuousOn_offAxis hSource).comp
      (continuousOn_id.prodMk continuousOn_const) hOff
  have hTCont : ContinuousOn (fun s => scalarRatio F s v) (Set.Icc ui u) :=
    (source_ratios_C1On hSource).1.continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) hPoints
  have hAbsInt : IntervalIntegrable
      (fun s => |blueshiftDensity F s v * scalarRatio F s v|) volume ui u :=
    (hDCont.mul hTCont).abs.intervalIntegrable_of_Icc hui
  have hUpperInt : IntervalIntegrable (fun s => CT*blueshiftDensity F s v) volume ui u :=
    (continuousOn_const.mul hDCont).intervalIntegrable_of_Icc hui
  have hPointwise : ∀ s ∈ Set.Icc ui u,
      |blueshiftDensity F s v * scalarRatio F s v| ≤ CT*blueshiftDensity F s v := by
    intro s hs
    have hD := source_blueshiftDensity_nonneg_on_offAxis hSource (hOff s hs)
    rw [abs_mul, abs_of_nonneg hD, mul_comm CT]
    exact mul_le_mul_of_nonneg_left (hT (s,v) (hPoints s hs)) hD
  have hMono := intervalIntegral.integral_mono_on hui hAbsInt hUpperInt hPointwise
  have hNorm : |∫ s in ui..u, blueshiftDensity F s v * scalarRatio F s v| ≤
      ∫ s in ui..u, |blueshiftDensity F s v * scalarRatio F s v| := by
    simpa only [Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_integral_norm (f := fun s =>
        blueshiftDensity F s v * scalarRatio F s v) (μ := volume) hui)
  have hDensityBound := selectedRay_blueshift_subsegment_integral_bound
    hSource hBlueshift hB hTerminal hui huv hv0
  have hIntegral : |∫ s in ui..u, blueshiftDensity F s v * scalarRatio F s v| ≤ CT*B := by
    apply hNorm.trans
    apply hMono.trans
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hDensityBound.2 hCT
  have hFTC := source_alphaRatio_ray_integral_closed hSource hBV410 hui huv hv0
  have hInitialV := hInitial v ⟨hui.trans huv.le,hv0⟩
  have hTriangle := abs_add_le (alphaRatio F ui v)
    (∫ s in ui..u, blueshiftDensity F s v * scalarRatio F s v)
  have hEq : alphaRatio F u v = alphaRatio F ui v +
      ∫ s in ui..u, blueshiftDensity F s v * scalarRatio F s v := by
    linarith only [hFTC]
  rw [hEq]
  exact hTriangle.trans (add_le_add hInitialV hIntegral)

/-- Exact frozen P05 provider; the axis bound is transferred by continuity. -/
theorem uniformScalarBounds_proved (ui : ℝ) (F : NullFields) :
    Internal.uniformScalarBounds ui F := by
  intro hOriginal B hB hBlueshift hBV410 hP03
  obtain ⟨ℓ,Λ,κ,hGeometry⟩ := hP03
  have hui0 := hOriginal.1
  have hSource := hOriginal.2.1
  have hGauge := hOriginal.2.2.1
  obtain ⟨CT,hCT,hT⟩ := source_scalarRatio_uniform_bound
    hSource hGauge hBlueshift hB hGeometry hui0
  obtain ⟨A0,hA0,hInitial⟩ := source_initial_alphaRatio_uniform_bound hSource hui0
  let CA := A0+CT*B
  have hCA : 0 < CA := by
    dsimp [CA]
    exact add_pos_of_pos_of_nonneg hA0 (mul_nonneg hCT.le hB)
  have hA : ∀ p ∈ (originalTriangle ui).points, |alphaRatio F p.1 p.2| ≤ CA := by
    rintro ⟨u,v⟩ hp
    obtain ⟨hui,huv,hu0,hv0⟩ := (originalTriangle_mem_iff ui (u,v)).mp hp
    by_cases hAxis : u = v
    · subst v
      have hSlicePoints : ∀ w ∈ Set.Icc u 0, (u,w) ∈ (originalTriangle ui).points := by
        intro w hw
        exact (originalTriangle_mem_iff ui (u,w)).mpr ⟨hui,hw.1,hu0,hw.2⟩
      have hACont : ContinuousOn (fun w => alphaRatio F u w) (Set.Icc u 0) :=
        (source_ratios_C1On hSource).2.continuousOn.comp
          (continuousOn_const.prodMk continuousOn_id) hSlicePoints
      apply initial_endpoint_bound_of_continuity hu0 hACont
      intro w hw
      exact alphaRatio_offAxis_bound hSource hBlueshift hB hGeometry.2.1 hBV410
        hT hCT.le hInitial hui hw.1 hw.2
    · exact alphaRatio_offAxis_bound hSource hBlueshift hB hGeometry.2.1 hBV410
        hT hCT.le hInitial hui (lt_of_le_of_ne huv hAxis) hv0
  refine ⟨2*(CT+CA), by positivity, ?_⟩
  intro p hp
  have hTp := hT p hp
  have hAp := hA p hp
  have hLambda := (hSource.2.2.1 p hp).1
  have hPhi : F.phi p.1 p.2 = alphaRatio F p.1 p.2 - scalarRatio F p.1 p.2 := by
    dsimp [alphaRatio,alpha,scalarRatio]
    field_simp [ne_of_gt hLambda]
    ring
  have hPhiBound : |alphaRatio F p.1 p.2 - scalarRatio F p.1 p.2| ≤
      |alphaRatio F p.1 p.2| + |scalarRatio F p.1 p.2| := by
    simpa only [sub_eq_add_neg, abs_neg] using
      abs_add_le (alphaRatio F p.1 p.2) (-scalarRatio F p.1 p.2)
  rw [hPhi]
  linarith only [hTp,hAp,hPhiBound]

end ExtensionPrinciple.Proofs
