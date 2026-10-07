import ExtensionPrinciple.Proofs.DyadicCrossings
import ExtensionPrinciple.Proofs.DyadicRadiusCalculus
import ExtensionPrinciple.Proofs.CylinderExistence

/-! Existence of arbitrarily long actual dyadic cylinders, latest TeX1888–1901.
The terminal-radius geometry and dyadic ratio limit provide cylinder availability. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem source_dyadicCylinder_exists_long {ui ε late b0 ℓ Λ κ T : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hLate : ui ≤ late) (hb0 : 0 < b0)
    (hCross : Internal.DyadicCrossingConclusion ui F ε late b0)
    (hT : 0 < T) (n0 : ℕ) :
    ∃ (n : ℕ) (vb : ℝ → ℝ), n0 ≤ n ∧
      T * Internal.dyadicRadius b0 n <
        Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 (n+1)) -
        Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 n) ∧
      Internal.IsRadiusCylinder (originalTriangle ui) F
        ⟨Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 n),
         Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 (n+1)),
         Internal.dyadicRadius b0 n,vb⟩ := by
  let un := fun n => Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 n)
  have hℓ : 0 < ℓ := hGeometry.1
  have hRadii := dyadicRadius_properties hb0
  have hRatio := hCross.2.2.2.1.comp (tendsto_add_atTop_nat 1)
  have hSmall : ∀ᶠ n : ℕ in atTop,
      Internal.dyadicRadius b0 (n+1) / (-un (n+1)) < ℓ/2 :=
    hRatio.eventually (Iio_mem_nhds (by positivity : (0:ℝ) < ℓ/2))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hSmall
  obtain ⟨n,hn,hGap⟩ := hCross.2.2.2.2 T hT (max n0 N)
  have hSmallN := hN n ((le_max_right n0 N).trans hn)
  have hNext := (hCross.1 (n+1)).2.2.1
  have hLower := (hGeometry.2.2.2.2 (un (n+1))
    ⟨hLate.trans hNext.1.le,hNext.2⟩).1
  have hRadiusAvailable : Internal.dyadicRadius b0 n ≤ F.r (un (n+1)) 0 := by
    have hRaw := (div_lt_iff₀ (neg_pos.mpr hNext.2)).mp hSmallN
    rw [(hRadii.1 n).2.2] at hRaw
    have hDouble := mul_lt_mul_of_pos_left hRaw (by norm_num : (0:ℝ) < 2)
    have hBound : Internal.dyadicRadius b0 n < ℓ*(-un (n+1)) := by
      nlinarith only [hDouble]
    exact hBound.le.trans hLower
  have hGapPos : un n < un (n+1) := by
    have hProduct := mul_pos hT (hRadii.1 n).1
    exact sub_pos.mp (hProduct.trans hGap)
  obtain ⟨vb,hC⟩ := source_radius_cylinder_exists hSource
    (hLate.trans (hCross.1 n).2.2.1.1.le) hGapPos hNext.2
    (hRadii.1 n).1 hRadiusAvailable
  exact ⟨n,vb,(le_max_left n0 N).trans hn,hGap,hC⟩

end ExtensionPrinciple.Proofs
