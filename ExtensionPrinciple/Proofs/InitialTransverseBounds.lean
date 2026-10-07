import ExtensionPrinciple.Proofs.RadialCalculus

/-! P04 initial transverse Lipschitz bounds, latest TeX 530–533.
They follow internally from C1 regularity on the compact actual initial segment. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

 theorem initial_lambda_theta_lipschitz_bounds {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F) (hui : ui < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ Set.Icc ui 0, ∀ w ∈ Set.Icc ui 0,
      |F.lambda ui v - F.lambda ui w| + |F.theta ui v - F.theta ui w| ≤
        C * |v - w| := by
  have hLambda := C1On_vSlice hSource.1.1 ui
  have hTheta := C1On_vSlice hSource.1.2.2.2.1 ui
  rw [originalTriangle_vSlice_eq_Icc ui ui le_rfl hui] at hLambda hTheta
  obtain ⟨L, hL⟩ := hLambda.exists_lipschitzOnWith (by norm_num)
    (convex_Icc ui 0) isCompact_Icc
  obtain ⟨T, hT⟩ := hTheta.exists_lipschitzOnWith (by norm_num)
    (convex_Icc ui 0) isCompact_Icc
  refine ⟨(L : ℝ) + (T : ℝ), by positivity, ?_⟩
  intro v hv w hw
  have hLv := hL.dist_le_mul v hv w hw
  have hTv := hT.dist_le_mul v hv w hw
  simp only [Real.dist_eq] at hLv hTv
  calc
    _ ≤ (L : ℝ) * |v - w| + (T : ℝ) * |v - w| := add_le_add hLv hTv
    _ = _ := by ring

end ExtensionPrinciple.Proofs
