import ExtensionPrinciple.Proofs.CollarLogLapseDerivative
import ExtensionPrinciple.Proofs.CharacteristicCalculus
import ExtensionPrinciple.Proofs.ReducedIdentities

/-! Exact outgoing logarithmic integral in latest TeX984–1000.
Both endpoints and the reference trace are certified on the actual source
domain; all interval regularity and integrability are obtained internally. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Integrate the source normalized-lapse logarithmic identity on an actual
closed outgoing segment, including a possible terminal endpoint at v=0. -/
theorem source_normalizedNuMargin_log_integral {ui u a b vstar : ℝ}
    {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (ha : (u,a) ∈ (originalTriangle ui).offAxis)
    (hb : (u,b) ∈ (originalTriangle ui).offAxis) (hab : a ≤ b)
    (hStar : (u,vstar) ∈ (originalTriangle ui).points) :
    Real.log ((F.nu u b/F.nu u vstar)/(1-mu F u b)) -
      Real.log ((F.nu u a/F.nu u vstar)/(1-mu F u a)) =
      ∫ v in a..b, F.lambda u v*(scalarRatio F u v)^2/F.r u v := by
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
  have hNu : ContinuousOn (F.nu u) (Set.Icc a b) :=
    ((C1On_vSlice hSource.1.2.1 u).continuousOn).mono hSlice
  have hLambda : ContinuousOn (F.lambda u) (Set.Icc a b) :=
    ((C1On_vSlice hSource.1.1 u).continuousOn).mono hSlice
  have hRadius : ContinuousOn (F.r u) (Set.Icc a b) :=
    (source_radius_continuousOn_vSegment hSource hui hu0).mono hIcc
  have hMu : ContinuousOn (fun v => mu F u v) (Set.Icc a b) :=
    hSource.2.1.2.2.1.comp (continuousOn_const.prodMk continuousOn_id) hPoints
  have hT : ContinuousOn (scalarRatio F u) (Set.Icc a b) :=
    (source_ratios_C1On hSource).1.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) hPoints
  have hMargin : ∀ v ∈ Set.Icc a b, 0 < 1-mu F u v :=
    fun v hv => sub_pos.mpr (hSource.2.2.1 (u,v) (hPoints v hv)).2.2.2
  have hStarNeg := (hSource.2.2.1 (u,vstar) hStar).2.1
  have hRatioPos : ∀ v ∈ Set.Icc a b,
      0 < (F.nu u v/F.nu u vstar)/(1-mu F u v) := by
    intro v hv
    exact div_pos (div_pos_of_neg_of_neg
      (hSource.2.2.1 (u,v) (hPoints v hv)).2.1 hStarNeg) (hMargin v hv)
  have hRatio : ContinuousOn
      (fun v => (F.nu u v/F.nu u vstar)/(1-mu F u v)) (Set.Icc a b) :=
    (hNu.div_const (F.nu u vstar)).div
      ((continuousOn_const (c := (1 : ℝ))).sub hMu)
      (fun v hv => ne_of_gt (hMargin v hv))
  have hLog : ContinuousOn
      (fun v => Real.log ((F.nu u v/F.nu u vstar)/(1-mu F u v)))
      (Set.Icc a b) := hRatio.log (fun v hv => ne_of_gt (hRatioPos v hv))
  have hRhs : ContinuousOn
      (fun v => F.lambda u v*(scalarRatio F u v)^2/F.r u v) (Set.Icc a b) :=
    (hLambda.mul (hT.pow 2)).div hRadius
      (fun v hv => ne_of_gt (hSource.2.1.2.2.2.2 (u,v) (hOff v hv)))
  let f : ScalarField := fun w v =>
    Real.log ((F.nu w v/F.nu u vstar)/(1-mu F w v))
  let rhs : ScalarField := fun w v => F.lambda w v*(scalarRatio F w v)^2/F.r w v
  let S : Set Point := {q | q.1=u ∧ q ∈ (originalTriangle ui).offAxis}
  have hLaw : HasVLaw (originalTriangle ui) f rhs S := by
    rintro ⟨w,v⟩ ⟨hwu,hOffAxis⟩
    change w=u at hwu
    subst w
    exact source_normalizedNuMargin_log_vLaw hSource hOffAxis hStar
  exact intervalIntegral_of_hasVLaw (f := f) (rhs := rhs) (S := S) hab hSlice
    (fun v hv => ⟨rfl,hOff v hv⟩) hLog hRhs hLaw

end ExtensionPrinciple.Proofs
