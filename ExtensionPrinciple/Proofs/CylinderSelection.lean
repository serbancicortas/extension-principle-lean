import ExtensionPrinciple.Proofs.LongCylinder
import ExtensionPrinciple.Proofs.DecayFailureThreshold
import ExtensionPrinciple.Proofs.LateConeSmallness
import ExtensionPrinciple.Proofs.RadiusEnvelopeDecay
import ExtensionPrinciple.Proofs.RadiusEnvelopeRightContinuity
import ExtensionPrinciple.Proofs.RadiusEnvelopeExterior

/-! Exact provider for frozen P21. Latest TeX1823–1915.
Failure localization, envelope estimates, crossings, geometry, boundary-time
partition and the same-cylinder high-mass witness are internally produced. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem longCylinderSelection_proved (ui : ℝ) (F : NullFields) :
    Internal.longCylinderSelection ui F := by
  intro hOriginal B _hB _hBlueshift hP03 hP18 hFailure eta hEta
  obtain ⟨ε,hε,hεEta,hBad⟩ := source_nondecay_arbitrarily_late_bad_points
    hOriginal.1 hFailure hEta
  obtain ⟨late,hLate,hLate0,hCone⟩ := terminal_decay_late_cone_smallness hOriginal.1 hε hP18
  obtain ⟨ℓ,Λ,κ,hGeometry⟩ := hP03
  have hEnvelope : Internal.EnvelopeConclusion ui F ε late := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro u hu
      exact source_radiusEnvelope_positive_bounded hOriginal hε
        ⟨hLate.le.trans hu.1,hu.2⟩ hBad
    · intro a ha b hb hab
      exact source_radiusEnvelope_antitoneOn hOriginal hε hBad
        ⟨hLate.le.trans ha.1,ha.2⟩ ⟨hLate.le.trans hb.1,hb.2⟩ hab
    · intro u hu
      exact source_radiusEnvelope_right_continuous hOriginal hε hLate.le hBad hu
    · exact source_radiusEnvelope_linear_decay hOriginal hε hLate.le hBad hP18
    · intro u hu t v hp hut hExterior
      exact source_radiusEnvelope_exterior_smallness hOriginal hε hLate.le hBad hCone
        hu hp hut hExterior
  have hPositive := (source_radiusEnvelope_positive_bounded hOriginal hε
    ⟨hLate.le,hLate0⟩ hBad).2.2.1
  let b0 := Internal.radiusEnvelope ui F ε late/2
  have hb0 : 0 < b0 := div_pos hPositive (by norm_num)
  have hInitial : b0 < Internal.radiusEnvelope ui F ε late := by
    dsimp [b0]
    linarith only [hPositive]
  have hCross := source_dyadicCrossing_conclusion hOriginal hε hLate.le hLate0 hBad hP18 hb0 hInitial
  have hLong := source_longCylinder_conclusion hOriginal hε hLate.le hBad hGeometry.1 hb0 hEnvelope hCross
  exact ⟨ε,late,ℓ,Λ,κ,b0,hε,hεEta,hLate.le,hLate0,hBad,hCone,hGeometry,
    hEnvelope,hb0,hInitial,hCross,hLong⟩

end ExtensionPrinciple.Proofs
