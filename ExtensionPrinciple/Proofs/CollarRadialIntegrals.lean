import ExtensionPrinciple.Proofs.JointMassCalculus
import ExtensionPrinciple.Proofs.CollarScalarTransport

/-! Exact radius-weight and mass-energy integrals used in the collar
Cauchy–Schwarz argument, latest TeX 387–388 and 1006–1012.
All endpoints and continuity are certified on the actual source segment. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The two exact outgoing primitives needed for the collar energy bound. -/
theorem source_collar_radial_integrals {ui u a b : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (ha : (u,a) ∈ (originalTriangle ui).offAxis)
    (hb : (u,b) ∈ (originalTriangle ui).offAxis) (hab : a ≤ b) :
    (∫ v in a..b, F.lambda u v / (F.r u v)^2) =
        (F.r u a)⁻¹ - (F.r u b)⁻¹ ∧
    (∫ v in a..b, (1-mu F u v)*F.lambda u v*(scalarRatio F u v)^2) =
        2*(F.m u b-F.m u a) := by
  rcases (originalTriangle_offAxis_mem_iff ui (u,a)).mp ha with ⟨hui,hua,_⟩
  have hb0 := ((originalTriangle_offAxis_mem_iff ui (u,b)).mp hb).2.2
  have hu0 : u < 0 := hua.trans_le (hab.trans hb0)
  have hIcc : Set.Icc a b ⊆ Set.Icc u 0 := Set.Icc_subset_Icc hua.le hb0
  have hOff : ∀ v ∈ Set.Icc a b, (u,v) ∈ (originalTriangle ui).offAxis := by
    intro v hv
    exact (originalTriangle_offAxis_mem_iff ui (u,v)).mpr
      ⟨hui,hua.trans_le hv.1,hv.2.trans hb0⟩
  have hPoints : ∀ v ∈ Set.Icc a b, (u,v) ∈ (originalTriangle ui).points :=
    fun v hv => (hOff v hv).1
  have hRadius := (source_radius_continuousOn_vSegment hSource hui hu0).mono hIcc
  have hLambda := (source_lambda_continuousOn_vSegment hSource hui hu0).mono hIcc
  have hMass := (source_mass_continuousOn_vSegment hSource hui hu0).mono hIcc
  have hRadiusNonzero : ∀ v ∈ Set.Icc a b, F.r u v ≠ 0 :=
    fun v hv => ne_of_gt (hSource.2.1.2.2.2.2 (u,v) (hOff v hv))
  have hMu : ContinuousOn (fun v => mu F u v) (Set.Icc a b) :=
    hSource.2.1.2.2.1.comp (continuousOn_const.prodMk continuousOn_id) hPoints
  have hT : ContinuousOn (scalarRatio F u) (Set.Icc a b) :=
    (source_ratios_C1On hSource).1.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) hPoints
  have hRhsR : ContinuousOn
      (fun v => F.lambda u v/(F.r u v)^2) (Set.Icc a b) :=
    hLambda.div (hRadius.pow 2) (fun v hv => pow_ne_zero 2 (hRadiusNonzero v hv))
  have hRhsM : ContinuousOn
      (fun v => (1-mu F u v)*F.lambda u v*(scalarRatio F u v)^2)
      (Set.Icc a b) :=
    (((continuousOn_const (c := (1 : ℝ))).sub hMu).mul hLambda).mul (hT.pow 2)
  rcases hSource.2.2.2 with ⟨_,hRadiusV,_,_,_,_,_,hMassV,_,_⟩
  have hRadiusLaw : HasVLaw (originalTriangle ui)
      (fun w v => -(F.r w v)⁻¹)
      (fun w v => F.lambda w v/(F.r w v)^2) (originalTriangle ui).offAxis := by
    intro p hp
    have hr := hSource.2.1.2.2.2.2 p hp
    have hDerivative := ((hRadiusV p hp.1).inv (ne_of_gt hr)).neg
    apply hDerivative.congr_deriv
    simp only [neg_div, neg_neg]
  have hMassLaw : HasVLaw (originalTriangle ui)
      (fun w v => 2*F.m w v)
      (fun w v => (1-mu F w v)*F.lambda w v*(scalarRatio F w v)^2)
      (originalTriangle ui).offAxis := by
    intro p hp
    have hLambdaPos := (hSource.2.2.1 p hp.1).1
    have hDerivative := (hMassV p hp).const_mul 2
    apply hDerivative.congr_deriv
    dsimp [scalarRatio]
    field_simp [ne_of_gt hLambdaPos]
  have hFTC_R := intervalIntegral_of_hasVLaw hab hPoints hOff
    (hRadius.inv₀ hRadiusNonzero).neg hRhsR hRadiusLaw
  have hFTC_M := intervalIntegral_of_hasVLaw hab hPoints hOff
    (hMass.const_mul 2) hRhsM hMassLaw
  constructor
  · calc
      _ = -(F.r u b)⁻¹ - -(F.r u a)⁻¹ := hFTC_R.symm
      _ = _ := by ring
  · calc
      _ = 2*F.m u b - 2*F.m u a := hFTC_M.symm
      _ = _ := by ring

end ExtensionPrinciple.Proofs
