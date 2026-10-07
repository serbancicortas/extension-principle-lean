import ExtensionPrinciple.Proofs.CoordinateMeasureTransport

/-! Positive-density substitution for a second boundary measure in the same
fixed outer coordinate, source TeX840–850. The inverse is the certified global
interval inverse. No finiteness or integrability estimate is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory
open scoped ENNReal

/-- Arbitrary nonnegative real-density measures (via ofReal) transport through
one certified coordinate by dividing by its positive derivative. -/
theorem coordinate_weighted_measure_transport {a b : ℝ} {f d : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hStrict : StrictMonoOn f (Set.Icc a b))
    (hD : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (d x) (Set.Icc a b) x)
    (hPositive : ∀ x ∈ Set.Icc a b, 0 < d x) (w : ℝ → ℝ) :
    Measure.map f ((volume.restrict (Set.Icc a b)).withDensity
      (fun x => ENNReal.ofReal (w x))) =
    (volume.restrict (Set.Icc (f a) (f b))).withDensity
      (fun y => ENNReal.ofReal
        (w (closedIntervalCoordinateInverse a b f y) /
          d (closedIntervalCoordinateInverse a b f y))) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  let ν : Measure ℝ := volume.restrict (Set.Icc (f a) (f b))
  let q : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal
    (w (closedIntervalCoordinateInverse a b f y) / d (closedIntervalCoordinateInverse a b f y))
  have hfAM : AEMeasurable f μ := hf.aemeasurable measurableSet_Icc
  have hfWeighted : AEMeasurable f (μ.withDensity (fun x => ENNReal.ofReal (w x))) :=
    hfAM.mono_ac (withDensity_absolutelyContinuous _ _)
  have hInverse := closedIntervalCoordinateInverse_properties hab hf hStrict
  apply Measure.ext
  intro S hS
  have hPreimage : NullMeasurableSet (f ⁻¹' S) μ := hfAM.nullMeasurableSet_preimage hS
  change Measure.map f (μ.withDensity (fun x => ENNReal.ofReal (w x))) S = ν.withDensity q S
  rw [Measure.map_apply_of_aemeasurable hfWeighted hS,withDensity_apply₀ _ hPreimage,
    withDensity_apply _ hS]
  have hJacobian := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hD
    hStrict.injOn (S.indicator q)
  rw [hf.image_Icc_of_monotoneOn hab.le hStrict.monotoneOn] at hJacobian
  have hIntegrands : (fun x => (f ⁻¹' S).indicator (fun z => ENNReal.ofReal (w z)) x) =ᵐ[μ]
      (fun x => ENNReal.ofReal |d x| * S.indicator q (f x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    by_cases hxS : f x ∈ S
    · have hxPre : x ∈ f ⁻¹' S := hxS
      rw [Set.indicator_of_mem hxPre,Set.indicator_of_mem hxS]
      dsimp [q]
      rw [hInverse.2.2.1 x hx,abs_of_pos (hPositive x hx),
        ENNReal.ofReal_div_of_pos (hPositive x hx),mul_comm]
      exact (ENNReal.div_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (hPositive x hx)))
        ENNReal.ofReal_ne_top).symm
    · have hxPre : x ∉ f ⁻¹' S := hxS
      rw [Set.indicator_of_notMem hxPre,Set.indicator_of_notMem hxS,mul_zero]
  calc
    (∫⁻ x in f ⁻¹' S, ENNReal.ofReal (w x) ∂μ) =
        ∫⁻ x, (f ⁻¹' S).indicator (fun z => ENNReal.ofReal (w z)) x ∂μ :=
      (lintegral_indicator₀ hPreimage _).symm
    _ = ∫⁻ x, ENNReal.ofReal |d x| * S.indicator q (f x) ∂μ :=
      lintegral_congr_ae hIntegrands
    _ = ∫⁻ y, S.indicator q y ∂ν := hJacobian.symm
    _ = ∫⁻ y in S, q y ∂ν := lintegral_indicator hS q

end ExtensionPrinciple.Proofs
