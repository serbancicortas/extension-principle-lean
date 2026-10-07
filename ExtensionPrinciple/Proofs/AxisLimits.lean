import ExtensionPrinciple.Proofs.LocalMassBounds

/-! Local limits at a fixed regular-axis point. All constants come from a
compact triangle strictly below the missing endpoint, as in TeX lines
332–355 and 397–415. These statements assert no uniform limit at (0,0). -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem outgoingSlice_eventually_closedTriangle {ui u b : ℝ}
    (hui : ui ≤ u) (hub : u < b) :
    ∀ᶠ v in 𝓝[(originalTriangle ui).vSlice u] u,
      (u, v) ∈ (closedTriangle ui b).points := by
  have hSliceEventually :
      ∀ᶠ v in 𝓝[(originalTriangle ui).vSlice u] u,
        v ∈ (originalTriangle ui).vSlice u := self_mem_nhdsWithin
  have hBopen : IsOpen {v : ℝ | v < b} := isOpen_lt continuous_id continuous_const
  have hBnhds : {v : ℝ | v < b} ∈ 𝓝 u := hBopen.mem_nhds hub
  have hBwithin : ∀ᶠ v in 𝓝[(originalTriangle ui).vSlice u] u, v < b :=
    Filter.mem_of_superset (inter_mem_nhdsWithin _ hBnhds) (by
      intro v hv
      exact hv.2)
  filter_upwards [hSliceEventually, hBwithin] with v hvSlice hvb
  have hvQ : (u, v) ∈ (originalTriangle ui).points := hvSlice
  rcases (originalTriangle_mem_iff ui (u, v)).mp hvQ with
    ⟨_, huv, _, _⟩
  change ui ≤ u ∧ u ≤ v ∧ u ≤ b ∧ v ≤ b
  exact ⟨hui, huv, le_of_lt hub, hvb.le⟩

theorem source_scalarRatio_tendsto_axis {ui u : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (hu0 : u < 0) :
    Tendsto (fun v => scalarRatio F u v)
      (𝓝[(originalTriangle ui).vSlice u] u) (𝓝 0) := by
  let Q := (originalTriangle ui).points
  have hAxis : (u, u) ∈ Q :=
    (originalTriangle_mem_iff ui (u, u)).mpr
      ⟨hui, le_rfl, hu0, le_of_lt hu0⟩
  have hAxisSlice : u ∈ (originalTriangle ui).vSlice u := hAxis
  have hSourceOriginal := hSource
  rcases hSource with ⟨_, hCentre, _, _⟩
  rcases hCentre.2.2.2.1 u hAxis with ⟨_, _, hThetaZero, _⟩
  have hTzero : scalarRatio F u u = 0 := by
    simp [scalarRatio, hThetaZero]
  have hRatioC1 := source_ratios_C1On hSourceOriginal
  have hSliceC1 := C1On_vSlice hRatioC1.1 u
  have hTcont : ContinuousOn (fun v => scalarRatio F u v)
      ((originalTriangle ui).vSlice u) := hSliceC1.continuousOn
  have hTAt : ContinuousWithinAt (fun v => scalarRatio F u v)
      ((originalTriangle ui).vSlice u) u := hTcont u hAxisSlice
  simpa [hTzero] using hTAt.tendsto

theorem source_radius_tendsto_axis {ui u : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (hu0 : u < 0) :
    Tendsto (fun v => F.r u v)
      (𝓝[(originalTriangle ui).vSlice u] u) (𝓝 0) := by
  have hSliceEq := originalTriangle_vSlice_eq_Icc ui u hui hu0
  have hRadiusCont := source_radius_continuousOn_vSegment hSource hui hu0
  have hRadiusAt : ContinuousWithinAt (F.r u) (Set.Icc u 0) u :=
    hRadiusCont u ⟨le_rfl, le_of_lt hu0⟩
  have hAxis : (u, u) ∈ (originalTriangle ui).points :=
    (originalTriangle_mem_iff ui (u, u)).mpr
      ⟨hui, le_rfl, hu0, le_of_lt hu0⟩
  rcases hSource with ⟨_, hCentre, _, _⟩
  have hRadiusZero := (hCentre.2.2.2.1 u hAxis).1
  rw [hSliceEq]
  simpa [hRadiusZero] using hRadiusAt.tendsto

theorem source_weightedAlphaDerivative_tendsto_axis
    {ui u : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (hu0 : u < 0) :
    Tendsto (fun v => weightedAlphaDerivative (originalTriangle ui) F u v)
      (𝓝[(originalTriangle ui).vSlice u] u) (𝓝 0) := by
  let b : ℝ := u / 2
  have hub : u < b := by dsimp [b]; linarith
  have huiB : ui ≤ b := le_trans hui hub.le
  have hb0 : b < 0 := by dsimp [b]; linarith
  obtain ⟨C, hCpos, hBound⟩ :=
    source_closedTriangle_weightedAlphaDerivative_O_radius hSource huiB hb0
  have hKEventually := outgoingSlice_eventually_closedTriangle hui hub
  have hRadiusTendsto := source_radius_tendsto_axis hSource hui hu0
  apply (Metric.tendsto_nhds).2
  intro ε hε
  have hSmallRadius : ∀ᶠ v in 𝓝[(originalTriangle ui).vSlice u] u,
      F.r u v < ε / C := by
    have hBall : Set.Iio (ε / C) ∈ 𝓝 0 :=
      Iio_mem_nhds (div_pos hε hCpos)
    exact hRadiusTendsto.eventually hBall
  filter_upwards [hKEventually, hSmallRadius] with v hvK hvRadius
  have hBoundAt :
      |weightedAlphaDerivative (originalTriangle ui) F u v| ≤ C * F.r u v :=
    hBound (u, v) hvK
  have hSmall : C * F.r u v < ε := by
    calc
      C * F.r u v < C * (ε / C) := mul_lt_mul_of_pos_left hvRadius hCpos
      _ = ε := by field_simp
  simpa [Real.dist_eq] using lt_of_le_of_lt hBoundAt hSmall

theorem source_massOverRadiusSq_tendsto_axis
    {ui u : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (hu0 : u < 0) :
    Tendsto (fun v => F.m u v / (F.r u v) ^ 2)
      (𝓝[(originalTriangle ui).vSlice u] u) (𝓝 0) := by
  let b : ℝ := u / 2
  have hub : u < b := by dsimp [b]; linarith
  have huiB : ui ≤ b := le_trans hui hub.le
  have hb0 : b < 0 := by dsimp [b]; linarith
  obtain ⟨C, hCpos, hMassBound⟩ :=
    source_closedTriangle_mass_O_radius_cube hSource huiB hb0
  have hKEventually := outgoingSlice_eventually_closedTriangle hui hub
  have hRadiusTendsto := source_radius_tendsto_axis hSource hui hu0
  apply (Metric.tendsto_nhds).2
  intro ε hε
  have hSmallRadius : ∀ᶠ v in 𝓝[(originalTriangle ui).vSlice u] u,
      F.r u v < ε / C := by
    have hBall : Set.Iio (ε / C) ∈ 𝓝 0 :=
      Iio_mem_nhds (div_pos hε hCpos)
    exact hRadiusTendsto.eventually hBall
  filter_upwards [hKEventually, hSmallRadius] with v hvK hvRadius
  change ui ≤ u ∧ u ≤ v ∧ u ≤ b ∧ v ≤ b at hvK
  have hMassBounds := hMassBound (u, v) hvK
  rcases lt_or_eq_of_le hvK.2.1 with huv' | huv
  ·
    have hpOff : (u, v) ∈ (originalTriangle ui).offAxis := by
      apply (originalTriangle_offAxis_mem_iff ui (u, v)).mpr
      rcases (originalTriangle_mem_iff ui (u, v)).mp
          (by
            apply (closedTriangle_subset_originalTriangle hb0)
            exact hvK) with
        ⟨hui', _, _, hv0⟩
      exact ⟨hui', huv', hv0⟩
    rcases hSource with ⟨_, hCentre, _, _⟩
    have hRadiusPos := hCentre.2.2.2.2 (u, v) hpOff
    have hRatioBound : |F.m u v / (F.r u v) ^ 2| ≤ C * F.r u v := by
      rw [abs_div, abs_of_nonneg hMassBounds.1, abs_of_pos (sq_pos_of_pos hRadiusPos)]
      apply (div_le_iff₀ (sq_pos_of_pos hRadiusPos)).2
      calc
        F.m u v ≤ C * (F.r u v) ^ 3 := hMassBounds.2
        _ = (C * F.r u v) * (F.r u v) ^ 2 := by ring
    have hSmall : C * F.r u v < ε := by
      calc
        C * F.r u v < C * (ε / C) := mul_lt_mul_of_pos_left hvRadius hCpos
        _ = ε := by field_simp
    simpa [Real.dist_eq, abs_div, abs_of_nonneg hMassBounds.1,
      abs_of_pos (sq_pos_of_pos hRadiusPos)] using lt_of_le_of_lt hRatioBound hSmall
  · rcases hSource with ⟨_, hCentre, _, _⟩
    have hAxisValues := hCentre.2.2.2.1 u
      ((originalTriangle_mem_iff ui (u, u)).mpr
        ⟨hui, le_rfl, hu0, le_of_lt hu0⟩)
    rcases hAxisValues with ⟨hRadiusZero, hMassZero, _, _⟩
    have hQuotientZero : F.m u v / (F.r u v) ^ 2 = 0 := by
      rw [← huv, hMassZero, hRadiusZero]
      simp
    simpa [hQuotientZero, Real.dist_eq] using hε

end ExtensionPrinciple.Proofs
