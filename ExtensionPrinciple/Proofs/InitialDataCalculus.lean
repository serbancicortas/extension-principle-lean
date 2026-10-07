import ExtensionPrinciple.Proofs.RadialCalculus

/-! Initial characteristic estimate from the fixed radius gauge and C¹ datum. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- On the initial characteristic, the weighted alpha derivative is the datum's
ordinary derivative with the fixed-gauge factor `2 * (v - ui)`. -/
theorem initial_weightedAlphaDerivative_formula {ui : ℝ} {F : NullFields}
    (hData : Internal.OriginalData ui F)
    {O : Set ℝ} {a0 : ℝ → ℝ}
    (hOpen : IsOpen O) (hIcc : Set.Icc ui 0 ⊆ O)
    (hC1 : ContDiffOn ℝ 1 a0 O)
    (hTrace : ∀ v ∈ Set.Icc ui 0, alpha F ui v = a0 v)
    {v : ℝ} (hv : v ∈ Set.Icc ui 0) :
    weightedAlphaDerivative (originalTriangle ui) F ui v =
      2 * (v - ui) * deriv a0 v := by
  rcases hData with ⟨hui0, hSource, hGauge, _⟩
  rcases hGauge with ⟨_, hGauge⟩
  have hLabels : v ∈ (originalTriangle ui).initialLabels := by
    change (ui, v) ∈ (originalTriangle ui).points
    exact (originalTriangle_mem_iff ui (ui, v)).mpr
      ⟨le_rfl, hv.1, hui0, hv.2⟩
  obtain ⟨hRadius, hLambda⟩ := hGauge v hLabels
  have hAlphaRatio : ∀ x ∈ Set.Icc ui 0,
      alphaRatio F ui x = 2 * a0 x := by
    intro x hx
    have hTraceX := hTrace x hx
    have hLambdaX := (hGauge x (by
      change (ui, x) ∈ (originalTriangle ui).points
      exact (originalTriangle_mem_iff ui (ui, x)).mpr
        ⟨le_rfl, hx.1, hui0, hx.2⟩)).2
    dsimp [alphaRatio]
    rw [hTraceX, hLambdaX]
    field_simp
  have hSlice : (originalTriangle ui).vSlice ui = Set.Icc ui 0 :=
    originalTriangle_vSlice_eq_Icc ui ui le_rfl hui0
  have hEqDeriv :
      derivWithin (alphaRatio F ui) (Set.Icc ui 0) v =
        derivWithin (fun x => 2 * a0 x) (Set.Icc ui 0) v := by
    apply derivWithin_congr
    · intro x hx
      exact hAlphaRatio x hx
    · exact hAlphaRatio v hv
  have hvO : v ∈ O := hIcc hv
  have hDiff : DifferentiableAt ℝ a0 v :=
    (hC1.differentiableOn_one v hvO).differentiableAt (hOpen.mem_nhds hvO)
  have hHasDeriv : HasDerivAt (fun x => 2 * a0 x) (2 * deriv a0 v) v := by
    exact hDiff.hasDerivAt.const_mul 2
  have hDerivWithin :
      derivWithin (fun x => 2 * a0 x) (Set.Icc ui 0) v = 2 * deriv a0 v := by
    calc
      derivWithin (fun x => 2 * a0 x) (Set.Icc ui 0) v =
          deriv (fun x => 2 * a0 x) v :=
        (hDiff.const_mul 2).derivWithin ((uniqueDiffOn_Icc hui0) v hv)
      _ = 2 * deriv a0 v := hHasDeriv.deriv
  have hRadiusAt := hRadius
  have hLambdaAt := hLambda
  change F.r ui v *
      (derivWithin (alphaRatio F ui) ((originalTriangle ui).vSlice ui) v /
        F.lambda ui v) = _
  rw [hSlice, hEqDeriv, hDerivWithin, hRadiusAt, hLambdaAt]
  norm_num
  ring

/-- The initial weighted alpha derivative is bounded on the full closed initial
segment, including both endpoints. -/
theorem initial_weightedAlphaDerivative_bound {ui : ℝ} {F : NullFields}
    (hData : Internal.OriginalData ui F) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Set.Icc ui 0,
      |weightedAlphaDerivative (originalTriangle ui) F ui v| ≤ C := by
  have hDataOriginal := hData
  rcases hData with ⟨hui0, hSource, hGauge, hDatum⟩
  rcases hDatum with ⟨O, a0, hOpen, hIcc, hC1, hTrace⟩
  have hDerivContinuousOnO : ContinuousOn (deriv a0) O :=
    hC1.continuousOn_deriv_of_isOpen hOpen (by norm_num)
  have hDerivContinuous : ContinuousOn (deriv a0) (Set.Icc ui 0) :=
    hDerivContinuousOnO.mono hIcc
  have hAbsContinuous : ContinuousOn (fun v => |deriv a0 v|) (Set.Icc ui 0) :=
    continuous_abs.comp_continuousOn hDerivContinuous
  have hCompact : IsCompact (Set.Icc ui 0) := isCompact_Icc
  have hNonempty : (Set.Icc ui 0).Nonempty := ⟨ui, ⟨le_rfl, le_of_lt hui0⟩⟩
  obtain ⟨x, hx, hMax⟩ := hCompact.exists_isMaxOn hNonempty hAbsContinuous
  let M : ℝ := |deriv a0 x|
  have hM : ∀ v ∈ Set.Icc ui 0, |deriv a0 v| ≤ M := by
    intro v hv
    exact hMax hv
  have hMNonneg : 0 ≤ M := abs_nonneg _
  let C : ℝ := 1 + 2 * (-ui) * M
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    have hu : 0 < -ui := neg_pos.mpr hui0
    positivity
  · intro v hv
    rw [initial_weightedAlphaDerivative_formula hDataOriginal hOpen hIcc hC1 hTrace hv]
    have hvLen : 0 ≤ v - ui := sub_nonneg.mpr hv.1
    have hvLenUpper : v - ui ≤ -ui := by linarith [hv.2]
    have hAbsBound : |2 * (v - ui) * deriv a0 v| ≤ 2 * (-ui) * M := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg hvLen]
      calc
        2 * (v - ui) * |deriv a0 v| ≤ 2 * (v - ui) * M :=
          mul_le_mul_of_nonneg_left (hM v hv) (by positivity)
        _ ≤ 2 * (-ui) * M := by
          calc
            2 * (v - ui) * M = (v - ui) * (2 * M) := by ring
            _ ≤ (-ui) * (2 * M) :=
              mul_le_mul_of_nonneg_right hvLenUpper (by positivity)
            _ = 2 * (-ui) * M := by ring
    dsimp [C]
    linarith

end ExtensionPrinciple.Proofs
