import ExtensionPrinciple.Proofs.BasicCalculus
import ExtensionPrinciple.Internal.Geometry

/-! The actual backwards incoming radius grows at least linearly, latest
TeX1749–1751 and1779. This is derived from RadiusU and produced P03 geometry. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_incoming_radius_linear_lower
    {ui a b v ℓ Λ κ : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hui : ui ≤ a) (hab : a ≤ b) (hbv : b ≤ v) (hv0 : v ≤ 0)
    (hb0 : b < 0) :
    F.r b v + ℓ*(b-a) ≤ F.r a v := by
  have hNu := source_nu_continuousOn_uSegment hSource hui hb0 hbv hv0
  have hInt : IntervalIntegrable (fun s => F.nu s v) volume a b :=
    hNu.intervalIntegrable_of_Icc hab
  have hBound : ∀ s ∈ Set.Icc a b, F.nu s v ≤ -ℓ := by
    intro s hs
    have hp : (s,v) ∈ (originalTriangle ui).points :=
      (originalTriangle_mem_iff ui (s,v)).mpr
        ⟨hui.trans hs.1,hs.2.trans hbv,lt_of_le_of_lt hs.2 hb0,hv0⟩
    have h := ((hGeometry.2.2.2.1 (s,v) hp).2.2.2.2)
    linarith only [h]
  have hCompare := intervalIntegral.integral_mono_on hab hInt
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => -ℓ) volume a b) hBound
  have hRadius := radius_u_integral hSource hui hab hb0 hbv hv0
  rw [intervalIntegral.integral_const] at hCompare
  rw [← hRadius] at hCompare
  simp only [smul_eq_mul] at hCompare
  linarith only [hCompare]

end ExtensionPrinciple.Proofs
