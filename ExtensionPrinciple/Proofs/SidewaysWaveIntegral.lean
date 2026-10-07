import ExtensionPrinciple.Proofs.SidewaysIncomingWave
import ExtensionPrinciple.Proofs.CharacteristicCalculus

/-! Once-integrated actual-source mixed wave law for P10, latest
TeX908–910,1110–1119. The compact segment stays strictly off the regular
axis; all continuity and integration hypotheses come from the source. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Integrate the incoming first derivative along an actual outgoing
compact segment. This is an original-coordinate step towards the sideways
identity, not an assumed Volterra equation or normalized-chart identity. -/
theorem shiftedScalarIncomingDerivative_v_integral
    {ui u a b : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F) (c : ℝ)
    (hui : ui ≤ u) (hua : u < a) (hab : a ≤ b) (hb0 : b ≤ 0) :
    (F.nu u b*(F.phi u b-c)+F.zeta u b)-
      (F.nu u a*(F.phi u a-c)+F.zeta u a) =
        -(∫ v in a..b, sidewaysWavePotential0 F u v*Internal.shiftedScalar F c u v) := by
  have hSegment : ∀ v ∈ Set.Icc a b, (u,v) ∈ (originalTriangle ui).offAxis := by
    intro v hv
    exact (originalTriangle_offAxis_mem_iff ui (u,v)).mpr
      ⟨hui,hua.trans_le hv.1,hv.2.trans hb0⟩
  have hSlice : Set.Icc a b ⊆ (originalTriangle ui).vSlice u :=
    fun v hv => (hSegment v hv).1
  have hMap : ContinuousOn (fun v : ℝ => (u,v)) (Set.Icc a b) :=
    continuousOn_const.prodMk continuousOn_id
  have hDerivativeContinuous := (shiftedScalarFirstDerivatives_C1On hSource c).1.continuousOn
  have hf : ContinuousOn (fun v => F.nu u v*(F.phi u v-c)+F.zeta u v)
      (Set.Icc a b) :=
    hDerivativeContinuous.comp hMap (fun v hv => (hSegment v hv).1)
  have hRadius : ContinuousOn (F.r u) (Set.Icc a b) :=
    hSource.2.1.1.comp hMap (fun v hv => (hSegment v hv).1)
  have hPhi : ContinuousOn (F.phi u) (Set.Icc a b) :=
    hSource.1.2.2.1.continuousOn.comp hMap (fun v hv => (hSegment v hv).1)
  have hPsi : ContinuousOn (Internal.shiftedScalar F c u) (Set.Icc a b) :=
    hRadius.mul (hPhi.sub continuousOn_const)
  have hPotential : ContinuousOn (sidewaysWavePotential0 F u) (Set.Icc a b) :=
    (source_sidewaysWavePotential0_continuousOn_original_offAxis hSource).comp hMap hSegment
  have hFTC := intervalIntegral_of_hasVLaw
    (f := fun s v => F.nu s v*(F.phi s v-c)+F.zeta s v)
    (rhs := fun s v => -sidewaysWavePotential0 F s v*Internal.shiftedScalar F c s v)
    hab hSlice hSegment hf (hPotential.neg.mul hPsi)
    (fun p hp => shiftedScalarIncomingDerivative_vLaw_eq_neg_sidewaysWavePotential0 hSource c hp)
  simpa only [neg_mul,intervalIntegral.integral_neg] using hFTC

end ExtensionPrinciple.Proofs
