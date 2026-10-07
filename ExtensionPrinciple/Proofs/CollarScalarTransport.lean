import ExtensionPrinciple.Proofs.CollarLogLapseIntegral

/-! Normalized scalar transport on actual outgoing collar rays, latest
TeX 391 (explicit zeta-V law), used in 1006–1012. The reference lapse is an actual certified source trace.
This is a differential/integral identity, not the Cauchy–Schwarz estimate. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Normalize the primitive zeta-V equation by the fixed same-ray boundary lapse. -/
theorem source_normalizedZeta_hasDerivWithinAt
    {D : TriangleDomain} {F : NullFields} {p : Point}
    (hSource : Internal.SourceSolution D F) (hp : p ∈ D.offAxis)
    {vstar : ℝ} (hStar : (p.1,vstar) ∈ D.points) :
    HasDerivWithinAt (fun v => F.zeta p.1 v / (-F.nu p.1 vstar))
      (F.lambda p.1 p.2 * (F.nu p.1 p.2 / F.nu p.1 vstar) *
        scalarRatio F p.1 p.2 / F.r p.1 p.2) (D.vSlice p.1) p.2 := by
  have hLambda := (hSource.2.2.1 p hp.1).1
  have hNuStar := (hSource.2.2.1 (p.1,vstar) hStar).2.1
  have hRadius := hSource.2.1.2.2.2.2 p hp
  rcases hSource.2.2.2 with ⟨_,_,_,_,_,_,_,_,_,hZetaV⟩
  have hDerivative := (hZetaV p hp).div_const (-F.nu p.1 vstar)
  apply hDerivative.congr_deriv
  dsimp [scalarRatio]
  field_simp [ne_of_gt hLambda, ne_of_lt hNuStar, ne_of_gt hRadius]

/-- Exact same-ray normalized scalar transport, with every trace certified. -/
theorem source_normalizedZeta_integral {ui u a b vstar : ℝ}
    {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (ha : (u,a) ∈ (originalTriangle ui).offAxis)
    (hb : (u,b) ∈ (originalTriangle ui).offAxis) (hab : a ≤ b)
    (hStar : (u,vstar) ∈ (originalTriangle ui).points) :
    F.zeta u b / (-F.nu u vstar) - F.zeta u a / (-F.nu u vstar) =
      ∫ v in a..b, F.lambda u v * (F.nu u v / F.nu u vstar) *
        scalarRatio F u v / F.r u v := by
  rcases (originalTriangle_offAxis_mem_iff ui (u,a)).mp ha with ⟨hui,hua,_⟩
  have hb0 := ((originalTriangle_offAxis_mem_iff ui (u,b)).mp hb).2.2
  have hu0 : u < 0 := hua.trans_le (hab.trans hb0)
  have hIcc : Set.Icc a b ⊆ Set.Icc u 0 := Set.Icc_subset_Icc hua.le hb0
  have hSlice : Set.Icc a b ⊆ (originalTriangle ui).vSlice u := by
    rw [originalTriangle_vSlice_eq_Icc ui u hui hu0]
    exact hIcc
  have hOff : ∀ v ∈ Set.Icc a b, (u,v) ∈ (originalTriangle ui).offAxis := by
    intro v hv
    exact (originalTriangle_offAxis_mem_iff ui (u,v)).mpr
      ⟨hui,hua.trans_le hv.1,hv.2.trans hb0⟩
  have hPoints : ∀ v ∈ Set.Icc a b, (u,v) ∈ (originalTriangle ui).points :=
    fun v hv => (hOff v hv).1
  have hZeta : ContinuousOn (F.zeta u) (Set.Icc a b) :=
    ((C1On_vSlice hSource.1.2.2.2.2 u).continuousOn).mono hSlice
  have hNu : ContinuousOn (F.nu u) (Set.Icc a b) :=
    ((C1On_vSlice hSource.1.2.1 u).continuousOn).mono hSlice
  have hLambda : ContinuousOn (F.lambda u) (Set.Icc a b) :=
    ((C1On_vSlice hSource.1.1 u).continuousOn).mono hSlice
  have hRadius : ContinuousOn (F.r u) (Set.Icc a b) :=
    (source_radius_continuousOn_vSegment hSource hui hu0).mono hIcc
  have hT : ContinuousOn (scalarRatio F u) (Set.Icc a b) :=
    (source_ratios_C1On hSource).1.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) hPoints
  have hRhs : ContinuousOn
      (fun v => F.lambda u v * (F.nu u v / F.nu u vstar) *
        scalarRatio F u v / F.r u v) (Set.Icc a b) :=
    ((hLambda.mul (hNu.div_const (F.nu u vstar))).mul hT).div hRadius
      (fun v hv => ne_of_gt (hSource.2.1.2.2.2.2 (u,v) (hOff v hv)))
  let f : ScalarField := fun w v => F.zeta w v / (-F.nu u vstar)
  let rhs : ScalarField := fun w v => F.lambda w v *
    (F.nu w v / F.nu u vstar) * scalarRatio F w v / F.r w v
  let S : Set Point := {q | q.1=u ∧ q ∈ (originalTriangle ui).offAxis}
  have hLaw : HasVLaw (originalTriangle ui) f rhs S := by
    intro q hq
    rcases q with ⟨w,v⟩
    rcases hq with ⟨hw,hq⟩
    change w=u at hw
    subst w
    exact source_normalizedZeta_hasDerivWithinAt hSource hq hStar
  exact intervalIntegral_of_hasVLaw (f := f) (rhs := rhs) (S := S)
    hab hSlice (fun v hv => ⟨rfl,hOff v hv⟩)
    (hZeta.div_const (-F.nu u vstar)) hRhs hLaw

end ExtensionPrinciple.Proofs
