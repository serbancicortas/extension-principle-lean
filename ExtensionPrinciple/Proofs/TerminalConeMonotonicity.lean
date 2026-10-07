import ExtensionPrinciple.Internal.TerminalCone
import ExtensionPrinciple.Proofs.ReducedIdentities

/-! The terminal mass monotonicity clause in P18, source TeX1720–1743.
This is only the source mass-law consequence; no terminal decay or blueshift
estimate is assumed or claimed here. -/

namespace ExtensionPrinciple.Proofs

/-- The mass on the limiting incoming ray is antitone in its original `u`
parameter on the full half-open interval. -/
theorem source_terminal_mass_antitoneOn {ui : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) :
    AntitoneOn (fun u => F.m u 0) (Set.Ico ui 0) := by
  rcases hOriginal with ⟨_hui0,hSource,_,_⟩
  intro a ha b hb hab
  have hSegment := mass_incoming_antitoneOn hSource ha.1 hab hb.2.le le_rfl hb.2
  exact hSegment ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

end ExtensionPrinciple.Proofs
