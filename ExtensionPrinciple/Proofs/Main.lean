import ExtensionPrinciple.Proofs.Decay
import ExtensionPrinciple.Proofs.Continuation

/-! Final joint adapter for the frozen source proposition. The BV existence
and uniqueness results remain explicit theorem inputs. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Uniformly bounded blueshift gives the source mass decay and, with the
explicit BV continuation and uniqueness inputs, continuation at the centre. -/
theorem uniformly_bounded_blueshift_and_continuation_proved
    (ui : ℝ) (F : NullFields) :
    ExtensionPrinciple.uniformly_bounded_blueshift_and_continuation ui F := by
  intro hui hRegularity hCentre hGauge hSigns hDatum
    hRu hRv hPhiU hPhiV hLambdaU hNuV hMassU hMassV hThetaU hZetaV
    hBV410 hBV52 hBV51 hBV31 hBlueshift
  let hData : Internal.OriginalData ui F :=
    ⟨hui,
      ⟨hRegularity, hCentre, hSigns,
        ⟨hRu, hRv, hPhiU, hPhiV, hLambdaU, hNuV, hMassU, hMassV,
          hThetaU, hZetaV⟩⟩,
      hGauge, hDatum⟩
  have hDecay : MuDecay ui F :=
    uniformly_bounded_blueshift_implies_mu_decay_proved ui F
      hui hRegularity hCentre hGauge hSigns hDatum
      hRu hRv hPhiU hPhiV hLambdaU hNuV hMassU hMassV hThetaU hZetaV
      hBV410 hBV52 hBlueshift
  have hContinuation := continuation_proved hData hDecay hBV51 hBV31
  exact ⟨hDecay, hContinuation⟩

end ExtensionPrinciple.Proofs
