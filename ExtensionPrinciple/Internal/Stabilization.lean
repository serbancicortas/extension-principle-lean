import ExtensionPrinciple.Internal.UniformObservation

/-! P17 statement only. TeX 1589–1661,1693–1718; dependencies P03,P07,P08,P16.
Both conclusions are joint. Finite variation is concluded, not assumed.
No balance law, boundary flux or interpolation estimate is another premise. -/
noncomputable section
namespace ExtensionPrinciple.Internal

/-- P17: one H,q,Cwork works for every admissible cylinder and every subinterval.
The unique nonnegative real variation value is exhibited inside the conclusion. -/
def intrinsicStabilization : Prop :=
  ∀ (κ K : ℝ), 0 < κ → K ≥ 1 →
    ∃ H q Cwork : ℝ, 0 < H ∧ 0 < q ∧ q < 1 ∧ 0 < Cwork ∧
      ∀ (D : TriangleDomain) (F : NullFields) (C : RadiusCylinder),
        SourceSolution D F → IsRadiusCylinder D F C → CylinderGeometry D F C κ K →
        ∀ a b : ℝ, C.a0 ≤ a → a ≤ b → b ≤ C.a1 →
          ∃ V : ℝ, IsVariationValue F C a b V ∧
            (boundaryDuration F C a b = H * C.radius →
              intrinsicBoundaryEnergy F C b ≤ q * intrinsicBoundaryEnergy F C a +
                Cwork * C.radius * V^2) ∧
            Real.sqrt (intrinsicBoundaryEnergy F C b) ≤
              Real.sqrt (intrinsicBoundaryEnergy F C a) + Real.sqrt (C.radius / 2) * V

end ExtensionPrinciple.Internal
