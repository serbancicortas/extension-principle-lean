import ExtensionPrinciple.Proofs.CylinderArrival
import ExtensionPrinciple.Proofs.CylinderExistence
import ExtensionPrinciple.Proofs.TerminalBlueshift

/-! Exact P03 provider: latest TeX 422–505. Every geometric estimate and
cylinder construction is proved internally; no BV black box is used. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem uniformGeometry_proved (ui : ℝ) (F : NullFields) :
    Internal.uniformGeometry ui F := by
  intro hData B hB hBlueshift
  obtain ⟨ℓ, Λ, κ, hG⟩ := source_pointwiseGeometry hData hB hBlueshift
  refine ⟨ℓ, Λ, κ, hG, ?_, ?_, ?_⟩
  · exact original_terminal_blueshift_bound hData.1 hData.2.1 hBlueshift
  · intro a0 a1 b hui ha01 ha10 hb hb1
    exact source_radius_cylinder_exists hData.2.1 hui ha01 ha10 hb hb1
  · intro C hC
    constructor
    · intro p hp
      exact (hG.2.2.2.1 p hp.1).2.2.1
    · intro C' hC' _ha0 _ha1 _hb
      constructor
      · intro u0 hu0 u hu
        exact pointwiseGeometry_cylinder_ray_lapse_bound hG hC' hu0 hu
      · intro u0 hu0 hBudget
        exact pointwiseGeometry_cylinder_arrival hData.2.1 hG hC' hu0 hBudget

end ExtensionPrinciple.Proofs
