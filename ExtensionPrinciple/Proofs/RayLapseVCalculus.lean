import ExtensionPrinciple.Proofs.RadialCalculus

/-! Logarithmic outgoing-slice calculus for P04's selected wedge.
Latest TeX 535–552; primitive radius/NuV laws remain explicit source inputs. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem log_negNu_vLaw_on_domain {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {p : Point} (hp : p ∈ D.offAxis) :
    HasDerivWithinAt (fun v => Real.log (-F.nu p.1 v))
      (mu F p.1 p.2 * F.lambda p.1 p.2 /
        ((1 - mu F p.1 p.2) * F.r p.1 p.2)) (D.vSlice p.1) p.2 := by
  have hNu : F.nu p.1 p.2 < 0 := (hSource.2.2.1 p hp.1).2.1
  have hRadius : 0 < F.r p.1 p.2 := hSource.2.1.2.2.2.2 p hp
  have hMargin : 0 < 1 - mu F p.1 p.2 :=
    sub_pos.mpr (hSource.2.2.1 p hp.1).2.2.2
  have hNuV := hSource.2.2.2.2.2.2.2.2.1 p hp
  have hLog := hNuV.neg.log (ne_of_gt (neg_pos.mpr hNu))
  have hValue : -focusingCoefficient F p.1 p.2 / (-F.nu p.1 p.2) =
      mu F p.1 p.2 * F.lambda p.1 p.2 /
        ((1 - mu F p.1 p.2) * F.r p.1 p.2) := by
    dsimp [focusingCoefficient]
    field_simp [ne_of_lt hNu, ne_of_gt hRadius, ne_of_gt hMargin]
  change HasDerivWithinAt (fun v => Real.log (-F.nu p.1 v))
    (-focusingCoefficient F p.1 p.2 / (-F.nu p.1 p.2)) (D.vSlice p.1) p.2 at hLog
  rw [hValue] at hLog
  exact hLog

theorem log_radius_vLaw_on_domain {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {p : Point} (hp : p ∈ D.offAxis) :
    HasDerivWithinAt (fun v => Real.log (F.r p.1 v))
      (F.lambda p.1 p.2 / F.r p.1 p.2) (D.vSlice p.1) p.2 := by
  exact (hSource.2.2.2.2.1 p hp.1).log
    (ne_of_gt (hSource.2.1.2.2.2.2 p hp))

end ExtensionPrinciple.Proofs
