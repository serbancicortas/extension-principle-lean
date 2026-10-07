import ExtensionPrinciple.Proofs.WeightedScalarRatioBounds
import ExtensionPrinciple.Proofs.ReducedIdentities

/-! Shared scalar and radial-derivative control, followed by the outgoing
log-radius variation estimate, from latest TeX 762–779. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- One source-derived constant controls the scalar ratio and its weighted
radial derivative, and hence its variation along every actual outgoing cone. -/
theorem source_scalarRatio_log_variation_bound {ui ℓ Λ κ : ℝ} {F : NullFields}
    (hData : Internal.OriginalData ui F)
    (hBV52 : WeightedAlphaDerivativeULaw (originalTriangle ui) F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hScalar : Internal.ScalarConclusion ui F) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧
      (∀ p ∈ (originalTriangle ui).offAxis,
        |scalarRatio F p.1 p.2| +
          |F.r p.1 p.2 * radialDerivative (originalTriangle ui) F
            (scalarRatio F) p.1 p.2| ≤ C0) ∧
      (∀ u a b, (u, a) ∈ (originalTriangle ui).offAxis →
        (u, b) ∈ (originalTriangle ui).offAxis → a ≤ b →
        |scalarRatio F u b - scalarRatio F u a| ≤
          C0 * Real.log (F.r u b / F.r u a)) := by
  obtain ⟨C0, hC0, hUniform⟩ :=
    source_uniformWeightedScalarRatio_bound hData hBV52 hGeometry hScalar
  have hSource : Internal.SourceSolution (originalTriangle ui) F := hData.2.1
  have hVariation : ∀ u a b, (u, a) ∈ (originalTriangle ui).offAxis →
      (u, b) ∈ (originalTriangle ui).offAxis → a ≤ b →
      |scalarRatio F u b - scalarRatio F u a| ≤
        C0 * Real.log (F.r u b / F.r u a) := by
    intro u a b ha hb hab
    rcases (originalTriangle_offAxis_mem_iff ui (u, a)).mp ha with
      ⟨hui, hua, ha0⟩
    rcases (originalTriangle_offAxis_mem_iff ui (u, b)).mp hb with
      ⟨_, hub, hb0⟩
    have hu0 : u < 0 := lt_of_lt_of_le hua (hab.trans hb0)
    have hIccUV : Set.Icc a b ⊆ Set.Icc u 0 :=
      Set.Icc_subset_Icc hua.le hb0
    have hPoints : ∀ x ∈ Set.Icc a b, (u, x) ∈ (originalTriangle ui).points := by
      intro x hx
      exact (originalTriangle_mem_iff ui (u, x)).mpr
        ⟨hui, le_trans hua.le hx.1, hu0, hx.2.trans hb0⟩
    have hOffAxis : ∀ x ∈ Set.Icc a b,
        (u, x) ∈ (originalTriangle ui).offAxis := by
      intro x hx
      exact (originalTriangle_offAxis_mem_iff ui (u, x)).mpr
        ⟨hui, lt_of_lt_of_le hua hx.1, hx.2.trans hb0⟩
    have hRadiusPos : ∀ x ∈ Set.Icc a b, 0 < F.r u x := by
      intro x hx
      exact hSource.2.1.2.2.2.2 (u, x) (hOffAxis x hx)
    have hLambdaPos : ∀ x ∈ Set.Icc a b, 0 < F.lambda u x := by
      intro x hx
      exact (hSource.2.2.1 (u, x) (hPoints x hx)).1
    have hRadiusCont : ContinuousOn (F.r u) (Set.Icc a b) :=
      (source_radius_continuousOn_vSegment hSource hui hu0).mono hIccUV
    have hRatioJoint := (source_ratios_C1On hSource).1.continuousOn
    have hRatioCont : ContinuousOn (scalarRatio F u) (Set.Icc a b) :=
      hRatioJoint.comp (continuousOn_const.prodMk continuousOn_id) hPoints
    have hLogCont : ContinuousOn
        (fun x => C0 * Real.log (F.r u x)) (Set.Icc a b) := by
      have hRNe : ∀ x ∈ Set.Icc a b, F.r u x ≠ 0 :=
        fun x hx => ne_of_gt (hRadiusPos x hx)
      exact continuousOn_const.mul (hRadiusCont.log hRNe)
    let plus : ℝ → ℝ := fun x => C0 * Real.log (F.r u x) + scalarRatio F u x
    let minus : ℝ → ℝ := fun x => C0 * Real.log (F.r u x) - scalarRatio F u x
    have hPlusCont : ContinuousOn plus (Set.Icc a b) := by
      exact hLogCont.add hRatioCont
    have hMinusCont : ContinuousOn minus (Set.Icc a b) := by
      exact hLogCont.sub hRatioCont
    have hIccSlice : Set.Icc a b ⊆ (originalTriangle ui).vSlice u := by
      rw [originalTriangle_vSlice_eq_Icc ui u hui hu0]
      exact hIccUV
    have hRatioSlice := C1On_vSlice (source_ratios_C1On hSource).1 u
    have hRatioDerivative : ∀ x ∈ Set.Icc a b,
        HasDerivWithinAt (fun y => scalarRatio F u y)
          (F.lambda u x * radialDerivative (originalTriangle ui) F
            (scalarRatio F) u x) (Set.Icc a b) x := by
      intro x hx
      have hLambda := hLambdaPos x hx
      have hDiff := (hRatioSlice.differentiableOn_one x
        (hIccSlice hx)).hasDerivWithinAt
      have hDiffIcc := hDiff.mono hIccSlice
      have hCoeff : derivWithin (scalarRatio F u)
          ((originalTriangle ui).vSlice u) x =
            F.lambda u x * radialDerivative (originalTriangle ui) F
              (scalarRatio F) u x := by
        dsimp [radialDerivative]
        field_simp [ne_of_gt hLambda]
      exact hDiffIcc.congr_deriv hCoeff
    have hRadiusV : HasVLaw (originalTriangle ui) F.r F.lambda
        (originalTriangle ui).points := by
      rcases hSource with ⟨_, _, _, hEquations⟩
      rcases hEquations with ⟨_, hRadiusV, _, _, _, _, _, _, _, _⟩
      exact hRadiusV
    have hRadiusDerivative : ∀ x ∈ Set.Icc a b,
        HasDerivWithinAt (F.r u) (F.lambda u x) (Set.Icc a b) x := by
      intro x hx
      have hWithin := hRadiusV (u, x) (hPoints x hx)
      exact hWithin.mono hIccSlice
    have hLogDerivative : ∀ x ∈ Set.Icc a b,
        HasDerivWithinAt (fun y => C0 * Real.log (F.r u y))
          (C0 * (F.lambda u x / F.r u x)) (Set.Icc a b) x := by
      intro x hx
      have hLog := (hRadiusDerivative x hx).log (ne_of_gt (hRadiusPos x hx))
      exact hLog.const_mul C0
    have hAbsSlope : ∀ x ∈ Set.Icc a b,
        |F.lambda u x * radialDerivative (originalTriangle ui) F
          (scalarRatio F) u x| ≤ C0 * (F.lambda u x / F.r u x) := by
      intro x hx
      have hUniformAt := hUniform (u, x) (hOffAxis x hx)
      have hRadBound : |F.r u x * radialDerivative (originalTriangle ui) F
          (scalarRatio F) u x| ≤ C0 := by
        have := abs_nonneg (scalarRatio F u x)
        linarith only [hUniformAt, this]
      have hLambda := hLambdaPos x hx
      have hRadius := hRadiusPos x hx
      have hFactor : 0 ≤ F.lambda u x / F.r u x :=
        div_nonneg hLambda.le hRadius.le
      have hAbsRadius : |F.r u x * radialDerivative (originalTriangle ui) F
          (scalarRatio F) u x| = F.r u x *
            |radialDerivative (originalTriangle ui) F (scalarRatio F) u x| := by
        rw [abs_mul, abs_of_pos hRadius]
      have hAbsLambda : |F.lambda u x * radialDerivative (originalTriangle ui) F
          (scalarRatio F) u x| = F.lambda u x *
            |radialDerivative (originalTriangle ui) F (scalarRatio F) u x| := by
        rw [abs_mul, abs_of_pos hLambda]
      have hAbsScale : (F.lambda u x / F.r u x) *
          |F.r u x * radialDerivative (originalTriangle ui) F
            (scalarRatio F) u x| =
          |F.lambda u x * radialDerivative (originalTriangle ui) F
            (scalarRatio F) u x| := by
        calc
          (F.lambda u x / F.r u x) *
              |F.r u x * radialDerivative (originalTriangle ui) F
                (scalarRatio F) u x| =
            (F.lambda u x / F.r u x) *
              (F.r u x * |radialDerivative (originalTriangle ui) F
                (scalarRatio F) u x|) := by rw [hAbsRadius]
          _ =
            F.lambda u x * |radialDerivative (originalTriangle ui) F
              (scalarRatio F) u x| := by field_simp [ne_of_gt hRadius]
          _ = |F.lambda u x * radialDerivative (originalTriangle ui) F
              (scalarRatio F) u x| := hAbsLambda.symm
      calc
        |F.lambda u x * radialDerivative (originalTriangle ui) F
            (scalarRatio F) u x| =
          (F.lambda u x / F.r u x) *
            |F.r u x * radialDerivative (originalTriangle ui) F
              (scalarRatio F) u x| := hAbsScale.symm
        _ ≤ (F.lambda u x / F.r u x) * C0 :=
          mul_le_mul_of_nonneg_left hRadBound hFactor
        _ = C0 * (F.lambda u x / F.r u x) := mul_comm _ _
    have hPlusDerivative : ∀ x ∈ Set.Icc a b,
        HasDerivWithinAt plus
          (C0 * (F.lambda u x / F.r u x) +
            F.lambda u x * radialDerivative (originalTriangle ui) F
              (scalarRatio F) u x) (Set.Icc a b) x := by
      intro x hx
      change HasDerivWithinAt
        (fun y => C0 * Real.log (F.r u y) + scalarRatio F u y)
        _ _ _
      exact (hLogDerivative x hx).add (hRatioDerivative x hx)
    have hMinusDerivative : ∀ x ∈ Set.Icc a b,
        HasDerivWithinAt minus
          (C0 * (F.lambda u x / F.r u x) -
            F.lambda u x * radialDerivative (originalTriangle ui) F
              (scalarRatio F) u x) (Set.Icc a b) x := by
      intro x hx
      change HasDerivWithinAt
        (fun y => C0 * Real.log (F.r u y) - scalarRatio F u y)
        _ _ _
      exact (hLogDerivative x hx).sub (hRatioDerivative x hx)
    have hPlusSlopeNonneg : ∀ x ∈ Set.Icc a b,
        0 ≤ C0 * (F.lambda u x / F.r u x) +
          F.lambda u x * radialDerivative (originalTriangle ui) F
            (scalarRatio F) u x := by
      intro x hx
      have hAbs := hAbsSlope x hx
      have hLower := neg_abs_le
        (F.lambda u x * radialDerivative (originalTriangle ui) F
          (scalarRatio F) u x)
      have hNonneg : 0 ≤ C0 * (F.lambda u x / F.r u x) :=
        mul_nonneg (by linarith only [hC0])
          (div_nonneg (hLambdaPos x hx).le (hRadiusPos x hx).le)
      linarith only [hLower, hAbs, hNonneg]
    have hMinusSlopeNonneg : ∀ x ∈ Set.Icc a b,
        0 ≤ C0 * (F.lambda u x / F.r u x) -
          F.lambda u x * radialDerivative (originalTriangle ui) F
            (scalarRatio F) u x := by
      intro x hx
      have hAbs := hAbsSlope x hx
      have hUpper := le_abs_self
        (F.lambda u x * radialDerivative (originalTriangle ui) F
          (scalarRatio F) u x)
      have hNonneg : 0 ≤ C0 * (F.lambda u x / F.r u x) :=
        mul_nonneg (by linarith only [hC0])
          (div_nonneg (hLambdaPos x hx).le (hRadiusPos x hx).le)
      linarith only [hAbs, hUpper, hNonneg]
    have hPlusMono : MonotoneOn plus (Set.Icc a b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (D := Set.Icc a b) (f' := fun x =>
          C0 * (F.lambda u x / F.r u x) +
            F.lambda u x * radialDerivative (originalTriangle ui) F
              (scalarRatio F) u x)
        (convex_Icc a b) hPlusCont ?_ ?_
      · intro x hx
        exact (hPlusDerivative x (interior_subset hx)).mono interior_subset
      · intro x hx
        exact hPlusSlopeNonneg x (interior_subset hx)
    have hMinusMono : MonotoneOn minus (Set.Icc a b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (D := Set.Icc a b) (f' := fun x =>
          C0 * (F.lambda u x / F.r u x) -
            F.lambda u x * radialDerivative (originalTriangle ui) F
              (scalarRatio F) u x)
        (convex_Icc a b) hMinusCont ?_ ?_
      · intro x hx
        exact (hMinusDerivative x (interior_subset hx)).mono interior_subset
      · intro x hx
        exact hMinusSlopeNonneg x (interior_subset hx)
    have hPlusEndpoints := hPlusMono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    have hMinusEndpoints := hMinusMono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    have hRadiusStrict := radius_outgoing_strictMonoOn hSource hui hu0
    have hRadiusOrder : F.r u a ≤ F.r u b :=
      hRadiusStrict.monotoneOn ⟨hua.le, ha0⟩ ⟨hub.le, hb0⟩ hab
    have hRadiusRatio : 1 ≤ F.r u b / F.r u a :=
      (one_le_div (hRadiusPos a ⟨le_rfl, hab⟩)).2 hRadiusOrder
    have hLogRatio : Real.log (F.r u b) - Real.log (F.r u a) =
        Real.log (F.r u b / F.r u a) :=
      (Real.log_div (ne_of_gt (hRadiusPos b ⟨hab, le_rfl⟩))
        (ne_of_gt (hRadiusPos a ⟨le_rfl, hab⟩))).symm
    have hLogNonneg : 0 ≤ Real.log (F.r u b / F.r u a) :=
      Real.log_nonneg hRadiusRatio
    have hBoundNonneg : 0 ≤ C0 * Real.log (F.r u b / F.r u a) :=
      mul_nonneg (by linarith only [hC0]) hLogNonneg
    have hUpper : scalarRatio F u b - scalarRatio F u a ≤
        C0 * Real.log (F.r u b / F.r u a) := by
      rw [← hLogRatio]
      dsimp [minus] at hMinusEndpoints
      linarith only [hMinusEndpoints]
    have hLower : -(C0 * Real.log (F.r u b / F.r u a)) ≤
        scalarRatio F u b - scalarRatio F u a := by
      rw [← hLogRatio]
      dsimp [plus] at hPlusEndpoints
      linarith only [hPlusEndpoints]
    exact abs_le.mpr ⟨hLower, hUpper⟩
  exact ⟨C0, hC0, hUniform, hVariation⟩

end ExtensionPrinciple.Proofs
