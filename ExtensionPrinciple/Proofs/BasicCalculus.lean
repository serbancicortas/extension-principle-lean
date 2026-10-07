import ExtensionPrinciple.Internal.BasicCalculus

/-! Basic original-triangle and characteristic-slice facts used by proof modules.
These lemmas only unfold the frozen domain definitions. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

theorem originalTriangle_mem_iff (ui : ℝ) (p : Point) :
    p ∈ (originalTriangle ui).points ↔
      ui ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 < 0 ∧ p.2 ≤ 0 := by
  simp [TriangleDomain.points, originalTriangle, puncturedTriangle]

theorem originalTriangle_offAxis_mem_iff (ui : ℝ) (p : Point) :
    p ∈ (originalTriangle ui).offAxis ↔
      ui ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 0 := by
  constructor
  · intro hp
    change p ∈ (originalTriangle ui).points ∧ p.1 < p.2 at hp
    rcases (originalTriangle_mem_iff ui p).mp hp.1 with
      ⟨hui, huv, hu0, hv0⟩
    exact ⟨hui, hp.2, hv0⟩
  · rintro ⟨hui, huv, hv0⟩
    have hu0 : p.1 < 0 := lt_of_lt_of_le huv hv0
    exact ⟨(originalTriangle_mem_iff ui p).mpr
      ⟨hui, le_of_lt huv, hu0, hv0⟩, huv⟩

theorem originalTriangle_vSlice_eq_Icc (ui u : ℝ) (hui : ui ≤ u) (hu0 : u < 0) :
    (originalTriangle ui).vSlice u = Set.Icc u 0 := by
  ext v
  simp [TriangleDomain.vSlice, TriangleDomain.points, originalTriangle,
    puncturedTriangle, hui, hu0]

theorem originalTriangle_uSlice_mem_iff (ui v u : ℝ) (hv0 : v ≤ 0) :
    u ∈ (originalTriangle ui).uSlice v ↔
      ui ≤ u ∧ u ≤ v ∧ u < 0 := by
  simp [TriangleDomain.uSlice, TriangleDomain.points, originalTriangle,
    puncturedTriangle, hv0]

theorem source_radius_continuousOn_vSegment {ui u : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (hu0 : u < 0) :
    ContinuousOn (F.r u) (Set.Icc u 0) := by
  have hJoint := hSource.2.1.1
  refine hJoint.comp (continuousOn_const.prodMk continuousOn_id) ?_
  intro v hv
  exact (originalTriangle_mem_iff ui (u, v)).mpr
    ⟨hui, hv.1, hu0, hv.2⟩

theorem source_lambda_continuousOn_vSegment {ui u : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (hu0 : u < 0) :
    ContinuousOn (F.lambda u) (Set.Icc u 0) := by
  have hJoint := hSource.1.1.continuousOn
  refine hJoint.comp (continuousOn_const.prodMk continuousOn_id) ?_
  intro v hv
  exact (originalTriangle_mem_iff ui (u, v)).mpr
    ⟨hui, hv.1, hu0, hv.2⟩

theorem source_radius_continuousOn_uSegment {ui a b v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ a) (hb0 : b < 0) (hbv : b ≤ v)
    (hv0 : v ≤ 0) :
    ContinuousOn (fun u => F.r u v) (Set.Icc a b) := by
  have hJoint := hSource.2.1.1
  refine hJoint.comp (continuousOn_id.prodMk continuousOn_const) ?_
  intro u hu
  exact (originalTriangle_mem_iff ui (u, v)).mpr
    ⟨hui.trans hu.1, hu.2.trans hbv, lt_of_le_of_lt hu.2 hb0, hv0⟩

theorem source_nu_continuousOn_uSegment {ui a b v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ a) (hb0 : b < 0) (hbv : b ≤ v)
    (hv0 : v ≤ 0) :
    ContinuousOn (fun u => F.nu u v) (Set.Icc a b) := by
  have hJoint := hSource.1.2.1.continuousOn
  refine hJoint.comp (continuousOn_id.prodMk continuousOn_const) ?_
  intro u hu
  exact (originalTriangle_mem_iff ui (u, v)).mpr
    ⟨hui.trans hu.1, hu.2.trans hbv, lt_of_le_of_lt hu.2 hb0, hv0⟩

theorem radius_v_integral {ui u a b : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (hu0 : u < 0) (hua : u ≤ a) (hab : a ≤ b)
    (hb0 : b ≤ 0) :
    F.r u b - F.r u a = ∫ v in a..b, F.lambda u v := by
  have hcontR := source_radius_continuousOn_vSegment hSource hui hu0
  have hcontLambda := source_lambda_continuousOn_vSegment hSource hui hu0
  have hIccSub : Set.Icc a b ⊆ Set.Icc u 0 :=
    Set.Icc_subset_Icc hua hb0
  have hcontR' : ContinuousOn (F.r u) (Set.Icc a b) := hcontR.mono hIccSub
  have hcontLambda' : ContinuousOn (F.lambda u) (Set.Icc a b) :=
    hcontLambda.mono hIccSub
  have hint : IntervalIntegrable (F.lambda u) volume a b :=
    hcontLambda'.intervalIntegrable_of_Icc hab
  have hDerivative : ∀ v ∈ Set.Ioo a b,
      HasDerivAt (F.r u) (F.lambda u v) v := by
    intro v hv
    have huv : u < v := lt_of_le_of_lt hua hv.1
    have hv0' : v < 0 := lt_of_lt_of_le hv.2 hb0
    have hOff : (u, v) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, v)).mpr ⟨hui, huv, le_of_lt hv0'⟩
    rcases hSource with ⟨_, _, _, hEquations⟩
    rcases hEquations with ⟨_, hRadiusV, _, _, _, _, _, _, _, _⟩
    have hWithin := hRadiusV (u, v) hOff.1
    rw [originalTriangle_vSlice_eq_Icc ui u hui hu0] at hWithin
    have hNhds : Set.Icc u 0 ∈ 𝓝 v := by
      apply Filter.mem_of_superset (Ioo_mem_nhds hv.1 hv.2)
      intro y hy
      exact ⟨hua.trans hy.1.le, hy.2.le.trans hb0⟩
    exact hWithin.hasDerivAt hNhds
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hab hcontR' hDerivative hint
  exact hEq.symm

theorem radius_u_integral {ui a b v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ a) (hab : a ≤ b) (hb0 : b < 0) (hbv : b ≤ v)
    (hv0 : v ≤ 0) :
    F.r b v - F.r a v = ∫ u in a..b, F.nu u v := by
  have hcontR := source_radius_continuousOn_uSegment hSource hui hb0 hbv hv0
  have hcontNu := source_nu_continuousOn_uSegment hSource hui hb0 hbv hv0
  have hint : IntervalIntegrable (fun u => F.nu u v) volume a b :=
    hcontNu.intervalIntegrable_of_Icc hab
  have hDerivative : ∀ u ∈ Set.Ioo a b,
      HasDerivAt (fun u => F.r u v) (F.nu u v) u := by
    intro u hu
    have hui' : ui ≤ u := hui.trans hu.1.le
    have huv : u < v := lt_of_lt_of_le hu.2 hbv
    have hOff : (u, v) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, v)).mpr ⟨hui', huv, hv0⟩
    rcases hSource with ⟨_, _, _, hEquations⟩
    rcases hEquations with ⟨hRadiusU, _, _, _, _, _, _, _, _, _⟩
    have hWithin := hRadiusU (u, v) hOff.1
    have hSliceNhds : (originalTriangle ui).uSlice v ∈ 𝓝 u := by
      apply Filter.mem_of_superset (Ioo_mem_nhds hu.1 hu.2)
      intro x hx
      exact (originalTriangle_uSlice_mem_iff ui v x hv0).mpr
        ⟨hui.trans hx.1.le, hx.2.le.trans hbv, hx.2.trans hb0⟩
    exact hWithin.hasDerivAt hSliceNhds
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hab hcontR hDerivative hint
  exact hEq.symm

theorem radius_eq_integral_lambda_from_axis {ui u v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (hu0 : u < 0) (huv : u ≤ v) (hv0 : v ≤ 0) :
    F.r u v = ∫ w in u..v, F.lambda u w := by
  have hRadius := radius_v_integral hSource hui hu0 le_rfl huv hv0
  have hAxisPoint : (u, u) ∈ (originalTriangle ui).points :=
    (originalTriangle_mem_iff ui (u, u)).mpr ⟨hui, le_rfl, hu0, le_of_lt hu0⟩
  rcases hSource with ⟨_, hCentre, _, _⟩
  have hAxisRadius : F.r u u = 0 := (hCentre.2.2.2.1 u hAxisPoint).1
  simpa [hAxisRadius] using hRadius

theorem radius_terminal_eq_integral_lambda {ui u : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (hu0 : u < 0) :
    F.r u 0 = ∫ v in u..0, F.lambda u v :=
  radius_eq_integral_lambda_from_axis hSource hui hu0 (le_of_lt hu0) le_rfl

end ExtensionPrinciple.Proofs
