import ExtensionPrinciple.Proofs.CollarFluxBounds

/-! Cumulative boundary mass bounds in latest TeX949–979 and1027.
The total fluxes are concrete integrals of the proved original-u densities.
No cumulative estimate is a source or root hypothesis. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Incoming flux on the entire certified collar cylinder interval. -/
def radiusCylinderIncomingFluxTotal (F : NullFields) (C : Internal.RadiusCylinder) : ℝ :=
  ∫ u in C.a0..C.a1, radiusCylinderIncomingFluxDensity F C u

/-- Outgoing flux on the entire certified collar cylinder interval. -/
def radiusCylinderOutgoingFluxTotal (F : NullFields) (C : Internal.RadiusCylinder) : ℝ :=
  ∫ u in C.a0..C.a1, radiusCylinderOutgoingFluxDensity F C u

private theorem nonnegative_partial_integral_bounds {a b u : ℝ} {f : ℝ → ℝ}
    (hu : u ∈ Set.Icc a b) (hf : ContinuousOn f (Set.Icc a b))
    (hNonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    0 ≤ (∫ x in a..u, f x) ∧ (∫ x in a..u, f x) ≤ (∫ x in a..b, f x) := by
  have hLeft : Set.Icc a u ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl hu.2
  have hRight : Set.Icc u b ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 le_rfl
  have hLeftIntegral : IntervalIntegrable f volume a u :=
    (hf.mono hLeft).intervalIntegrable_of_Icc hu.1
  have hRightIntegral : IntervalIntegrable f volume u b :=
    (hf.mono hRight).intervalIntegrable_of_Icc hu.2
  have hLeftNonneg := intervalIntegral.integral_nonneg (μ := volume) hu.1
    (fun x hx => hNonneg x (hLeft hx))
  have hRightNonneg := intervalIntegral.integral_nonneg (μ := volume) hu.2
    (fun x hx => hNonneg x (hRight hx))
  have hSum := intervalIntegral.integral_add_adjacent_intervals
    hLeftIntegral hRightIntegral
  exact ⟨hLeftNonneg,by linarith only [hSum,hRightNonneg]⟩

/-- The concrete total fluxes bound boundary mass at every certified time. -/
theorem radiusCylinder_boundaryMass_cumulative_bounds
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C) :
    0 ≤ radiusCylinderIncomingFluxTotal F C ∧
      0 ≤ radiusCylinderOutgoingFluxTotal F C ∧
      ∀ u ∈ Set.Icc C.a0 C.a1,
        Internal.boundaryTrace C F.m C.a0-radiusCylinderOutgoingFluxTotal F C ≤
          Internal.boundaryTrace C F.m u ∧
        Internal.boundaryTrace C F.m u ≤
          Internal.boundaryTrace C F.m C.a0+radiusCylinderIncomingFluxTotal F C := by
  obtain ⟨hIncoming,hOutgoing,hNonneg⟩ :=
    radiusCylinder_boundaryFlux_densities_continuous_nonnegative hSource hC
  have hTop : C.a1 ∈ Set.Icc C.a0 C.a1 := ⟨hC.1.le,le_rfl⟩
  have hIncomingTotal := (nonnegative_partial_integral_bounds hTop hIncoming
    (fun u hu => (hNonneg u hu).1)).1
  have hOutgoingTotal := (nonnegative_partial_integral_bounds hTop hOutgoing
    (fun u hu => (hNonneg u hu).2)).1
  refine ⟨hIncomingTotal,hOutgoingTotal,?_⟩
  intro u hu
  obtain ⟨hIncoming0,hIncomingBound⟩ := nonnegative_partial_integral_bounds hu
    hIncoming (fun x hx => (hNonneg x hx).1)
  obtain ⟨hOutgoing0,hOutgoingBound⟩ := nonnegative_partial_integral_bounds hu
    hOutgoing (fun x hx => (hNonneg x hx).2)
  have hBalance := radiusCylinder_boundaryMass_balance hSource hC
    (a := C.a0) (b := u) ⟨le_rfl,hC.1.le⟩ hu hu.1
  change 0 ≤ radiusCylinderIncomingFluxTotal F C at hIncomingTotal
  change 0 ≤ radiusCylinderOutgoingFluxTotal F C at hOutgoingTotal
  change (∫ x in C.a0..u, radiusCylinderIncomingFluxDensity F C x) ≤
    radiusCylinderIncomingFluxTotal F C at hIncomingBound
  change (∫ x in C.a0..u, radiusCylinderOutgoingFluxDensity F C x) ≤
    radiusCylinderOutgoingFluxTotal F C at hOutgoingBound
  constructor
  · linarith only [hBalance,hIncoming0,hOutgoingBound]
  · linarith only [hBalance,hOutgoing0,hIncomingBound]

end ExtensionPrinciple.Proofs
