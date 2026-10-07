import ExtensionPrinciple.Proofs.CollarMassLogDerivative
import ExtensionPrinciple.Proofs.CharacteristicCalculus
import ExtensionPrinciple.Proofs.ReducedIdentities

/-! Exact mass-logarithm comparison integral, latest TeX989–997.
The terminal gap comes from the collar budget in its consumer. Monotonicity
produces the denominator bound on the whole actual outgoing segment. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The annular comparison denominator has an exact logarithmic primitive;
only a terminal local gap is needed, and segment positivity is proved. -/
theorem source_collarMass_log_integral {ui u a b R : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (ha : (u,a) ∈ (originalTriangle ui).offAxis)
    (hb : (u,b) ∈ (originalTriangle ui).offAxis) (hab : a ≤ b)
    (hGap : 2*F.m u b < R) :
    Real.log (R-2*F.m u a)-Real.log (R-2*F.m u b) =
      ∫ v in a..b, (1-mu F u v)*(F.theta u v)^2 /
        (F.lambda u v*(R-2*F.m u v)) := by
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
  have hMassMono := mass_outgoing_monotoneOn hSource hui hu0
  have hGapAll : ∀ v ∈ Set.Icc a b, 2*F.m u v < R := by
    intro v hv
    have hMass := hMassMono (hIcc hv) ⟨hua.le.trans hab,hb0⟩ hv.2
    exact (mul_le_mul_of_nonneg_left hMass (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hGap
  have hDenPos : ∀ v ∈ Set.Icc a b, 0 < R-2*F.m u v :=
    fun v hv => sub_pos.mpr (hGapAll v hv)
  have hMass : ContinuousOn (F.m u) (Set.Icc a b) :=
    (source_mass_continuousOn_vSegment hSource hui hu0).mono hIcc
  have hDen : ContinuousOn (fun v => R-2*F.m u v) (Set.Icc a b) :=
    (continuousOn_const (c := R)).sub
      ((continuousOn_const (c := (2 : ℝ))).mul hMass)
  have hLog : ContinuousOn (fun v => Real.log (R-2*F.m u v)) (Set.Icc a b) :=
    hDen.log (fun v hv => ne_of_gt (hDenPos v hv))
  have hMu : ContinuousOn (fun v => mu F u v) (Set.Icc a b) :=
    hSource.2.1.2.2.1.comp (continuousOn_const.prodMk continuousOn_id) hPoints
  have hTheta : ContinuousOn (F.theta u) (Set.Icc a b) :=
    ((C1On_vSlice hSource.1.2.2.2.1 u).continuousOn).mono hSlice
  have hLambda : ContinuousOn (F.lambda u) (Set.Icc a b) :=
    ((C1On_vSlice hSource.1.1 u).continuousOn).mono hSlice
  have hDensity : ContinuousOn
      (fun v => (1-mu F u v)*(F.theta u v)^2/
        (F.lambda u v*(R-2*F.m u v))) (Set.Icc a b) :=
    (((continuousOn_const (c := (1 : ℝ))).sub hMu).mul (hTheta.pow 2)).div
      (hLambda.mul hDen) (fun v hv => ne_of_gt
        (mul_pos (hSource.2.2.1 (u,v) (hPoints v hv)).1 (hDenPos v hv)))
  let f : ScalarField := fun w v => Real.log (R-2*F.m w v)
  let rhs : ScalarField := fun w v =>
    -((1-mu F w v)*(F.theta w v)^2/(F.lambda w v*(R-2*F.m w v)))
  let S : Set Point := {q | q.1=u ∧ q.2 ∈ Set.Icc a b ∧
    q ∈ (originalTriangle ui).offAxis}
  have hLaw : HasVLaw (originalTriangle ui) f rhs S := by
    rintro ⟨w,v⟩ ⟨hwu,hv,hOffAxis⟩
    change w=u at hwu
    subst w
    exact source_collarMass_log_hasDerivWithinAt hSource hOffAxis (hGapAll v hv)
  have hFTC := intervalIntegral_of_hasVLaw (f := f) (rhs := rhs) (S := S)
    hab hSlice (fun v hv => ⟨rfl,hv,hOff v hv⟩) hLog hDensity.neg hLaw
  change Real.log (R-2*F.m u b)-Real.log (R-2*F.m u a) =
    ∫ v in a..b, -((1-mu F u v)*(F.theta u v)^2/
      (F.lambda u v*(R-2*F.m u v))) at hFTC
  rw [intervalIntegral.integral_neg] at hFTC
  linarith only [hFTC]

end ExtensionPrinciple.Proofs
