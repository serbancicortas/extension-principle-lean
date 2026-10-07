import ExtensionPrinciple.Proofs.BasicCalculus

/-! A local regular-axis identity obtained from characteristic radius FTC. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_axis_radius_integral_balance {ui u h : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (hu0 : u < 0) (hh : 0 < h) (hhu : h < -u) :
    (∫ v in u..u + h, F.lambda u v) +
      ∫ s in u..u + h, F.nu s (u + h) = 0 := by
  have hv0 : u + h < 0 := by linarith
  have hEnd : u < u + h := by linarith
  have hTop : u + h ≤ 0 := le_of_lt hv0
  have hOut := radius_eq_integral_lambda_from_axis hSource hui hu0
    (le_of_lt hEnd) hTop
  have hAxisPoint : (u + h, u + h) ∈ (originalTriangle ui).points :=
    (originalTriangle_mem_iff ui (u + h, u + h)).mpr
      ⟨hui.trans (le_of_lt hEnd), le_rfl, hv0, le_of_lt hv0⟩
  have hIn := radius_u_integral hSource hui (le_of_lt hEnd) hv0
    le_rfl hTop
  rcases hSource with ⟨_, hCentre, _, _⟩
  have hAxisRadius : F.r (u + h) (u + h) = 0 :=
    (hCentre.2.2.2.1 (u + h) hAxisPoint).1
  rw [hAxisRadius, hOut] at hIn
  linarith

theorem source_axis_nu_add_lambda {ui u : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (hu0 : u < 0) :
    F.nu u u + F.lambda u u = 0 := by
  let axis : Point := (u, u)
  have hAxisPoint : axis ∈ (originalTriangle ui).points := by
    apply (originalTriangle_mem_iff ui axis).mpr
    exact ⟨hui, le_rfl, hu0, le_of_lt hu0⟩
  have hLambdaContOn := hSource.1.1.continuousOn
  have hNuContOn := hSource.1.2.1.continuousOn
  have hLambdaAt := hLambdaContOn axis hAxisPoint
  have hNuAt := hNuContOn axis hAxisPoint
  by_contra hNe
  have hAbsPos : 0 < |F.nu u u + F.lambda u u| := abs_pos.mpr hNe
  let ε := |F.nu u u + F.lambda u u| / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  rcases (Metric.continuousWithinAt_iff.mp hLambdaAt) ε hε with
    ⟨deltaLam, hDeltaLam, hLamClose⟩
  rcases (Metric.continuousWithinAt_iff.mp hNuAt) ε hε with
    ⟨deltaNu, hDeltaNu, hNuClose⟩
  let δ := min deltaLam deltaNu
  have hδ : 0 < δ := lt_min hDeltaLam hDeltaNu
  have hMinusU : 0 < -u := neg_pos.mpr hu0
  let h := min δ (-u) / 2
  have hh : 0 < h := by dsimp [h]; positivity
  have hSmallδ : h < δ := by
    dsimp [h]
    calc
      min δ (-u) / 2 < min δ (-u) := by linarith [lt_min hδ hMinusU]
      _ ≤ δ := min_le_left _ _
  have hSmallLam : h < deltaLam := lt_of_lt_of_le hSmallδ (min_le_left _ _)
  have hSmallNu : h < deltaNu := lt_of_lt_of_le hSmallδ (min_le_right _ _)
  have hSmallU : h < -u := by
    dsimp [h]
    calc
      min δ (-u) / 2 < min δ (-u) := by linarith [lt_min hδ hMinusU]
      _ ≤ -u := min_le_right _ _
  have hv0 : u + h < 0 := by linarith
  have hEnd : u < u + h := by linarith
  have hTop : u + h ≤ 0 := le_of_lt hv0
  have hWidth : (u + h) - u = h := by ring
  have hBalance := source_axis_radius_integral_balance hSource hui hu0 hh hSmallU

  have hLambdaCont := source_lambda_continuousOn_vSegment hSource hui hu0
  have hLambdaInt : IntervalIntegrable (F.lambda u) volume u (u + h) :=
    (hLambdaCont.mono (Set.Icc_subset_Icc le_rfl hTop)).intervalIntegrable_of_Icc
      (le_of_lt hEnd)
  have hNuCont := source_nu_continuousOn_uSegment hSource hui hv0 le_rfl hTop
  have hNuInt : IntervalIntegrable (fun s => F.nu s (u + h)) volume u (u + h) :=
    hNuCont.intervalIntegrable_of_Icc (le_of_lt hEnd)
  have hConstLambdaInt : IntervalIntegrable (fun _ : ℝ => F.lambda u u)
      volume u (u + h) := intervalIntegrable_const
  have hConstNuInt : IntervalIntegrable (fun _ : ℝ => F.nu u u)
      volume u (u + h) := intervalIntegrable_const

  have hLambdaClose : ∀ x ∈ Set.Icc u (u + h),
      |F.lambda u x - F.lambda u u| < ε := by
    intro x hx
    have hPoint : (u, x) ∈ (originalTriangle ui).points :=
      (originalTriangle_mem_iff ui (u, x)).mpr
        ⟨hui, hx.1, hu0, hx.2.trans hTop⟩
    have hDist : dist (u, x) (u, u) < deltaLam := by
      have hbound : dist (u, x) (u, u) ≤ h := by
        rw [Prod.dist_eq]
        apply max_le
        · simpa using hh.le
        · change |x - u| ≤ h
          rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
          linarith [hx.2, hWidth]
      exact lt_of_le_of_lt hbound hSmallLam
    have hClose := hLamClose hPoint hDist
    simpa [Real.dist_eq, axis] using hClose

  have hNuClose : ∀ x ∈ Set.Icc u (u + h),
      |F.nu x (u + h) - F.nu u u| < ε := by
    intro x hx
    have hPoint : (x, u + h) ∈ (originalTriangle ui).points :=
      (originalTriangle_mem_iff ui (x, u + h)).mpr
        ⟨hui.trans hx.1, hx.2, lt_of_le_of_lt hx.2 hv0, hTop⟩
    have hDist : dist (x, u + h) (u, u) < deltaNu := by
      have hbound : dist (x, u + h) (u, u) ≤ h := by
        rw [Prod.dist_eq]
        apply max_le
        · change |x - u| ≤ h
          rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
          linarith [hx.2, hWidth]
        · change |(u + h) - u| ≤ h
          rw [hWidth, abs_of_pos hh]
      exact lt_of_le_of_lt hbound hSmallNu
    have hClose := hNuClose hPoint hDist
    simpa [Real.dist_eq, axis] using hClose

  have hLambdaNorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ε) (f := fun x => F.lambda u x - F.lambda u u) (by
      intro x hx
      have hxIcc : x ∈ Set.Icc u (u + h) := by
        have hx' : x ∈ Set.Ioc u (u + h) := by
          rw [← Set.uIoc_of_le (a := u) (b := u + h) (le_of_lt hEnd)]
          exact hx
        exact ⟨hx'.1.le, hx'.2⟩
      simpa [Real.norm_eq_abs] using le_of_lt (hLambdaClose x hxIcc))
  have hNuNorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ε) (f := fun x => F.nu x (u + h) - F.nu u u) (by
      intro x hx
      have hxIcc : x ∈ Set.Icc u (u + h) := by
        have hx' : x ∈ Set.Ioc u (u + h) := by
          rw [← Set.uIoc_of_le (a := u) (b := u + h) (le_of_lt hEnd)]
          exact hx
        exact ⟨hx'.1.le, hx'.2⟩
      simpa [Real.norm_eq_abs] using le_of_lt (hNuClose x hxIcc))
  have hLambdaError :
      |(∫ x in u..u + h, F.lambda u x) - h * F.lambda u u| ≤ ε * h := by
    have hCentered :
        (∫ x in u..u + h, F.lambda u x - F.lambda u u) =
          (∫ x in u..u + h, F.lambda u x) - h * F.lambda u u := by
      rw [intervalIntegral.integral_sub hLambdaInt hConstLambdaInt]
      simp [intervalIntegral.integral_const, smul_eq_mul, hWidth]
    calc
      |(∫ x in u..u + h, F.lambda u x) - h * F.lambda u u|
          = ‖∫ x in u..u + h, F.lambda u x - F.lambda u u‖ := by
            rw [Real.norm_eq_abs, hCentered]
      _ ≤ ε * |(u + h) - u| := hLambdaNorm
      _ = ε * h := by rw [hWidth, abs_of_pos hh]
  have hNuError :
      |(∫ x in u..u + h, F.nu x (u + h)) - h * F.nu u u| ≤ ε * h := by
    have hCentered :
        (∫ x in u..u + h, F.nu x (u + h) - F.nu u u) =
          (∫ x in u..u + h, F.nu x (u + h)) - h * F.nu u u := by
      rw [intervalIntegral.integral_sub hNuInt hConstNuInt]
      simp [intervalIntegral.integral_const, smul_eq_mul, hWidth]
    calc
      |(∫ x in u..u + h, F.nu x (u + h)) - h * F.nu u u|
          = ‖∫ x in u..u + h, F.nu x (u + h) - F.nu u u‖ := by
            rw [Real.norm_eq_abs, hCentered]
      _ ≤ ε * |(u + h) - u| := hNuNorm
      _ = ε * h := by rw [hWidth, abs_of_pos hh]

  have hSumEq : -(h * (F.lambda u u + F.nu u u)) =
      ((∫ x in u..u + h, F.lambda u x) - h * F.lambda u u) +
        ((∫ x in u..u + h, F.nu x (u + h)) - h * F.nu u u) := by
    calc
      -(h * (F.lambda u u + F.nu u u)) =
          0 - h * F.lambda u u - h * F.nu u u := by ring
      _ = ((∫ x in u..u + h, F.lambda u x) +
          ∫ x in u..u + h, F.nu x (u + h)) -
          h * F.lambda u u - h * F.nu u u := by rw [hBalance]
      _ = _ := by ring
  have hErrorSum :
      |((∫ x in u..u + h, F.lambda u x) - h * F.lambda u u) +
        ((∫ x in u..u + h, F.nu x (u + h)) - h * F.nu u u)| ≤
          2 * ε * h := by
    calc
      |((∫ x in u..u + h, F.lambda u x) - h * F.lambda u u) +
          ((∫ x in u..u + h, F.nu x (u + h)) - h * F.nu u u)|
          ≤ |(∫ x in u..u + h, F.lambda u x) - h * F.lambda u u| +
            |(∫ x in u..u + h, F.nu x (u + h)) - h * F.nu u u| := abs_add_le _ _
      _ ≤ ε * h + ε * h := add_le_add hLambdaError hNuError
      _ = 2 * ε * h := by ring
  have hContradiction : |h * (F.lambda u u + F.nu u u)| ≤ 2 * ε * h := by
    calc
      |h * (F.lambda u u + F.nu u u)| =
          |-(h * (F.lambda u u + F.nu u u))| := by rw [abs_neg]
      _ = |((∫ x in u..u + h, F.lambda u x) - h * F.lambda u u) +
          ((∫ x in u..u + h, F.nu x (u + h)) - h * F.nu u u)| :=
            congrArg abs hSumEq
      _ ≤ 2 * ε * h := hErrorSum
  dsimp [ε] at hContradiction
  rw [abs_mul, abs_of_pos hh] at hContradiction
  rw [add_comm (F.lambda u u) (F.nu u u)] at hContradiction
  nlinarith [mul_pos hh hAbsPos]

end ExtensionPrinciple.Proofs
