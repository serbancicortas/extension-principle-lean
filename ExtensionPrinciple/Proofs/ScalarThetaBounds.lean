import ExtensionPrinciple.Proofs.ScalarWidthClosure
import ExtensionPrinciple.Proofs.ScalarConcentration
import ExtensionPrinciple.Proofs.InitialTransverseBounds

/-! P04 uniform theta bound, latest TeX 683–699. The actual compact running
maximum supplies every conditional width/concentration witness internally.
No rectangle estimate or maximizer is assumed as a theorem premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_theta_uniform_bound
    {ui B ℓ Λ κ : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hGauge : InitialGauge ui (originalTriangle ui) F)
    (hBlueshift : Internal.CompleteBlueshiftBound ui F B) (hB : 0 ≤ B)
    (hGeometry : Internal.GeometryWitness ui F B ℓ Λ κ) (hui0 : ui < 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ (originalTriangle ui).points, |F.theta p.1 p.2| ≤ K := by
  obtain ⟨δ,hδ,hδΛ,hClose⟩ := selectedRectangle_theta_bootstrap_closed
    hSource hGauge hBlueshift hB hGeometry hui0
  obtain ⟨Cinit,hCinit,hInitialLip⟩ := initial_lambda_theta_lipschitz_bounds hSource hui0
  have hΛ := hGeometry.1.2.1
  have hκ := hGeometry.1.2.2.1
  have hInitialSize : 0 ≤ Cinit*(-ui) := mul_nonneg hCinit (neg_nonneg.mpr hui0.le)
  have hBudget : 0 < 16*Λ/(κ*δ) := by positivity
  let K : ℝ := 1+Cinit*(-ui)+2+16*Λ/(κ*δ)
  have hK : 0 < K := by dsimp [K]; positivity
  have hKinitial : Cinit*(-ui) ≤ K := by dsimp [K]; linarith only [hBudget]
  have hKtwo : 2 ≤ K := by dsimp [K]; linarith only [hInitialSize,hBudget]
  have hKbudget : 16*Λ/(κ*δ) ≤ K := by dsimp [K]; linarith only [hInitialSize]
  refine ⟨K,hK,?_⟩
  rintro ⟨U,vstar⟩ hp
  obtain ⟨hUiU,hUV,hU0,hV0⟩ := (originalTriangle_mem_iff ui (U,vstar)).mp hp
  by_cases hAxis : U = vstar
  · subst vstar
    have hAxisData := hSource.2.1.2.2.2.1 U hp
    rw [hAxisData.2.2.1,abs_zero]
    exact hK.le
  · have hUVstrict : U < vstar := lt_of_le_of_ne hUV hAxis
    have hpOff : (U,vstar) ∈ (originalTriangle ui).offAxis := ⟨hp,hUVstrict⟩
    have hRU : 0 < F.r U vstar := hSource.2.1.2.2.2.2 _ hpOff
    have hWidthZero : Λ*(0 : ℝ) ≤ F.r U vstar/2 := by
      rw [mul_zero]
      exact div_nonneg hRU.le (by norm_num)
    have hCert := selectedRectangleMaximum_certified hSource hGeometry.1
      hUiU hUVstrict hV0 (le_rfl : (0 : ℝ) ≤ 0) hWidthZero
    obtain ⟨s,hs,σ,hσ,hEq,hUpper⟩ := hCert.2 0 ⟨le_rfl,le_rfl⟩
    simp only [zero_mul,sub_zero] at hEq hUpper
    let M := 1+selectedRectangleMaximum F ui U vstar 0
    have hM : 1 ≤ M := by
      dsimp [M]
      rw [hEq]
      linarith only [abs_nonneg (F.theta s vstar)]
    have hMax : |F.theta s vstar| = M-1 := by dsimp [M]; linarith only [hEq]
    have hEval : |F.theta U vstar| ≤ M-1 := by
      have h := hUpper U ⟨hUiU,le_rfl⟩ 0 ⟨le_rfl,by norm_num⟩
      dsimp [M]
      linarith only [h]
    have hSelected : ∀ t ∈ Set.Icc ui s, |F.theta t vstar| ≤ M-1 := by
      intro t ht
      have h := hUpper t ⟨ht.1,ht.2.trans hs.2⟩ 0 ⟨le_rfl,by norm_num⟩
      dsimp [M]
      linarith only [h]
    by_cases hInitial : s = ui
    · have hUiStar : ui ≤ vstar := hUiU.trans hUV
      have hpInitialAxis : (ui,ui) ∈ (originalTriangle ui).points :=
        (originalTriangle_mem_iff ui (ui,ui)).mpr ⟨le_rfl,le_rfl,hui0,hui0.le⟩
      have hThetaInitialAxis := (hSource.2.1.2.2.2.1 ui hpInitialAxis).2.2.1
      have hLip := hInitialLip vstar ⟨hUiStar,hV0⟩ ui ⟨le_rfl,hui0.le⟩
      rw [hThetaInitialAxis,sub_zero,abs_of_nonneg (sub_nonneg.mpr hUiStar)] at hLip
      have hLambdaAbs := abs_nonneg (F.lambda ui vstar-F.lambda ui ui)
      have hInitialTheta : |F.theta ui vstar| ≤ Cinit*(vstar-ui) := by
        linarith only [hLip,hLambdaAbs]
      have hInitialCap : Cinit*(vstar-ui) ≤ Cinit*(-ui) :=
        mul_le_mul_of_nonneg_left (by linarith only [hV0]) hCinit
      rw [hInitial] at hMax
      exact hEval.trans (hMax.symm.le.trans (hInitialTheta.trans (hInitialCap.trans hKinitial)))
    · by_cases hSmall : M < 2
      · have hBound : |F.theta U vstar| ≤ 2 := by linarith only [hEval,hSmall]
        exact hBound.trans hKtwo
      · have hM2 : 2 ≤ M := le_of_not_gt hSmall
        have hsV : s < vstar := lt_of_le_of_lt hs.2 hUVstrict
        have hpS : (s,vstar) ∈ (originalTriangle ui).offAxis :=
          (originalTriangle_offAxis_mem_iff ui (s,vstar)).mpr ⟨hs.1,hsV,hV0⟩
        have hRS : 0 < F.r s vstar := hSource.2.1.2.2.2.2 _ hpS
        have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM
        have hScale := mul_le_mul_of_nonneg_right hδΛ hRS.le
        have hMscale := mul_le_mul_of_nonneg_left hM hRS.le
        have hWidth : Λ*(δ*F.r s vstar/M) ≤ F.r s vstar/2 := by
          rw [← mul_div_assoc]
          apply (div_le_iff₀ hMpos).mpr
          have hNumerator : Λ*δ*F.r s vstar ≤ (F.r s vstar/2)*M := by
            nlinarith only [hScale,hMscale,hRS.le]
          simpa only [mul_assoc] using hNumerator
        have hVariation := hClose s vstar M hs.1 hsV hV0 hM hSelected
        have hStrip : ∀ w ∈ Set.Icc (vstar-δ*F.r s vstar/M) vstar,
            |F.theta s w-F.theta s vstar| ≤ M/4 :=
          hVariation s ⟨hs.1,le_rfl⟩
        have hConcentration := selectedWedge_scalar_concentration hSource hGeometry.1
          hs.1 hsV hV0 hδ hM2 hWidth hMax hStrip
        have hFinal : |F.theta U vstar| ≤ 16*Λ/(κ*δ) := by
          linarith only [hEval,hConcentration]
        exact hFinal.trans hKbudget

end ExtensionPrinciple.Proofs
