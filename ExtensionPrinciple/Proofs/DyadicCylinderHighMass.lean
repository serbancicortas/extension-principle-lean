import ExtensionPrinciple.Proofs.DyadicCrossings
import ExtensionPrinciple.Proofs.RadiusEnvelopeBounds

/-! A late bad point and boundary mass witness in the same selected cylinder.
Latest TeX1902–1915. The real supremum is used only after certification. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_dyadicCylinder_lateHighMassWitness {ui ε late b0 : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) (hε : 0 < ε) (hLate : ui ≤ late)
    (hBad : Internal.ArbitrarilyLateBadPoints ui F ε)
    (hCross : Internal.DyadicCrossingConclusion ui F ε late b0)
    (n : ℕ) (vb : ℝ → ℝ)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F
      ⟨Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 n),
       Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 (n+1)),
       Internal.dyadicRadius b0 n,vb⟩)
    {uStar : ℝ}
    (huStar : uStar ∈ Set.Ico
      (Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 n))
      (Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 (n+1)))) :
    Internal.LateHighMassWitness ui F
      ⟨Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 n),
       Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 (n+1)),
       Internal.dyadicRadius b0 n,vb⟩ ε uStar := by
  let un := fun k => Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 k)
  let bn := Internal.dyadicRadius b0 n
  have hStar : uStar ∈ Set.Ico ui 0 :=
    ⟨hLate.trans ((hCross.1 n).2.2.1.1.le.trans huStar.1),
      huStar.2.trans (hCross.1 (n+1)).2.2.1.2⟩
  have hEnv := source_radiusEnvelope_positive_bounded hOriginal hε hStar hBad
  have hHalf : bn/2 < Internal.radiusEnvelope ui F ε uStar :=
    (hCross.1 n).2.2.2.2.2 uStar huStar
  obtain ⟨ρ,hρ,hρHalf⟩ := exists_lt_of_lt_csSup hEnv.1 hHalf
  obtain ⟨t,v,hp,hStarT,hExcess,hEq⟩ := hρ
  have hLeftMember : F.r t v ∈ Internal.badRadii ui F ε (un n) :=
    ⟨t,v,hp,huStar.1.trans hStarT,hExcess,rfl⟩
  have hLeftDomain : un n ∈ Set.Ico ui 0 :=
    ⟨hLate.trans (hCross.1 n).2.2.1.1.le,(hCross.1 n).2.2.1.2⟩
  have hLeftCert := source_radiusEnvelope_positive_bounded hOriginal hε hLeftDomain hBad
  have hRadiusUpper : F.r t v ≤ bn :=
    (le_csSup hLeftCert.2.1 hLeftMember).trans (hCross.1 n).2.2.2.1
  have hRadiusHalf : bn/2 < F.r t v := hEq ▸ hρHalf
  have hTBefore : t < un (n+1) := by
    by_contra hNot
    have hNextMember : F.r t v ∈ Internal.badRadii ui F ε (un (n+1)) :=
      ⟨t,v,hp,le_of_not_gt hNot,hExcess,rfl⟩
    have hNextDomain : un (n+1) ∈ Set.Ico ui 0 :=
      ⟨hLate.trans (hCross.1 (n+1)).2.2.1.1.le,(hCross.1 (n+1)).2.2.1.2⟩
    have hNextCert := source_radiusEnvelope_positive_bounded hOriginal hε hNextDomain hBad
    have hBound := (le_csSup hNextCert.2.1 hNextMember).trans
      (hCross.1 (n+1)).2.2.2.1
    have hHalving : Internal.dyadicRadius b0 (n+1) = bn/2 := by
      dsimp [bn,Internal.dyadicRadius]
      rw [pow_succ]
      field_simp [pow_ne_zero n (by norm_num : (2:ℝ) ≠ 0)]
    rw [hHalving] at hBound
    exact (not_lt_of_ge hBound) hRadiusHalf
  have hTCylinder : t ∈ Set.Icc (un n) (un (n+1)) :=
    ⟨huStar.1.trans hStarT,hTBefore.le⟩
  have hFace := hC.2.2 t hTCylinder
  obtain ⟨huit,htv,ht0,hv0⟩ := (originalTriangle_mem_iff ui (t,v)).mp hp
  have hVB : v ≤ vb t := by
    by_contra hNot
    have hStrict := radius_outgoing_strictMonoOn hOriginal.2.1 huit ht0
      ⟨hFace.1.2.le,(originalTriangle_mem_iff ui (t,vb t)).mp hFace.1.1 |>.2.2.2⟩
      ⟨htv,hv0⟩ (lt_of_not_ge hNot)
    rw [hFace.2] at hStrict
    exact (not_lt_of_ge hRadiusUpper) hStrict
  have hMass := mass_outgoing_monotoneOn hOriginal.2.1 huit ht0
    ⟨htv,hv0⟩
    ⟨hFace.1.2.le,(originalTriangle_mem_iff ui (t,vb t)).mp hFace.1.1 |>.2.2.2⟩ hVB
  have hRpos : 0 < F.r t v :=
    (source_bad_point_radius_upper hOriginal hε hStar hp hStarT hExcess).1
  rw [mu_eq_mass_ratio_on hOriginal.2.1 hp] at hExcess
  have hNumerator := (lt_div_iff₀ hRpos).mp hExcess
  refine ⟨t,v,hp,hStarT,hTBefore,hRadiusHalf,hRadiusUpper,?_,?_⟩
  · rwa [mu_eq_mass_ratio_on hOriginal.2.1 hp]
  · change ε*bn/4 < F.m t (vb t)
    nlinarith only [hNumerator,hRadiusHalf,hε,hMass]

end ExtensionPrinciple.Proofs
