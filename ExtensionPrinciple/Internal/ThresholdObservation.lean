import ExtensionPrinciple.Internal.BoundaryEnergy

/-! P11 statement only. TeX 1030–1150; dependencies P03,P07,P08,P09,P10 and
source-local solution laws. No blueshift, scalar bootstrap or interpolation premise.
Threshold and quantitative orders stay joint as ruled by the user. -/
noncomputable section
namespace ExtensionPrinciple.Internal

/-- Source threshold observation at fixed constants for every admissible cylinder/c. -/
def ThresholdObservationAt (κ K ε Cε eε : ℝ) : Prop :=
  ∀ (D : TriangleDomain) (F : NullFields) (C : RadiusCylinder),
    SourceSolution D F → IsRadiusCylinder D F C → CylinderGeometry D F C κ K →
    ε ≤ 2 * boundaryTrace C F.m C.a0 / C.radius →
    2 * boundaryTrace C F.m C.a0 / C.radius ≤ 1 - κ →
    boundaryDuration F C C.a0 C.a1 = Cε * C.radius →
    ∀ c : ℝ, eε * C.radius < boundaryObservation F C c C.a0 C.a1

/-- P11: functions Cε,eε are chosen before ε and all cylinder/field/shift data;
one order constant and one small-ε threshold depend only on κ,K. -/
def thresholdBoundaryObservation : Prop :=
  ∀ (κ K : ℝ), 0 < κ → K ≥ 1 →
    ∃ (Cε eε : ℝ → ℝ) (Corder ε0 : ℝ), 0 < Corder ∧ 0 < ε0 ∧
      (∀ ε : ℝ, 0 < ε → 0 < Cε ε ∧ 0 < eε ε ∧
        ThresholdObservationAt κ K ε (Cε ε) (eε ε)) ∧
      (∀ ε : ℝ, 0 < ε → ε < ε0 →
        Cε ε ≤ Corder * (1 + |Real.log ε|) ∧
        ε^3 / (Corder * (1 + |Real.log ε|)^2) ≤ eε ε)

end ExtensionPrinciple.Internal
