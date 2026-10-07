import ExtensionPrinciple.Internal.Stabilization
import ExtensionPrinciple.Proofs.IntrinsicStabilizationOriginal
import ExtensionPrinciple.Proofs.IntrinsicEnergyTranslation
import ExtensionPrinciple.Proofs.CylinderSourceNormalization
import ExtensionPrinciple.Proofs.CylinderGeometryNormalization

/-! Exact adapter for the frozen intrinsic-stabilization predicate, latest
TeX 1589–1661. The
original-domain source assembly is transported back through the actual
label-translation identities; the frozen conclusion order is preserved. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem intrinsicStabilization_proved : Internal.intrinsicStabilization := by
  intro κ K hκ hK
  obtain ⟨H,q,Cwork,hH,hqPos,hqLt,hCworkPos,hOriginal⟩ :=
    source_radiusCylinder_intrinsic_stabilization hκ hK
  refine ⟨H,q,Cwork,hH,hqPos,hqLt,hCworkPos,?_⟩
  intro D F C hSource hC hGeometry a b ha hab hb
  let c : ℝ := D.endpoint
  let F' : NullFields := translatedFields c F
  let C' : Internal.RadiusCylinder := translatedCylinder c C
  have hSource' :
      Internal.SourceSolution (originalTriangle (D.initial-c)) F' := by
    simpa only [F',c] using source_solution_original_normalization hSource
  have hC' :
      Internal.IsRadiusCylinder (originalTriangle (D.initial-c)) F' C' := by
    simpa only [F',C',c] using radiusCylinder_original_normalization hC
  have hGeometry' :
      Internal.CylinderGeometry (originalTriangle (D.initial-c)) F' C' κ K := by
    simpa only [F',C',c] using cylinderGeometry_original_normalization hGeometry
  have ha' : C'.a0 ≤ a-c := by
    change C.a0-c ≤ a-c
    exact sub_le_sub_right ha c
  have hab' : a-c ≤ b-c := sub_le_sub_right hab c
  have hb' : b-c ≤ C'.a1 := by
    change b-c ≤ C.a1-c
    exact sub_le_sub_right hb c
  obtain ⟨V,hVariation',hSqrt',hRecurrence'⟩ :=
    hOriginal hSource' hC' hGeometry' ha' hab' hb'
  have hVariationEq := boundaryVariation_translatedCylinder c F C a b
  have hVariation : Internal.IsVariationValue F C a b V := by
    refine ⟨hVariation'.1,?_⟩
    calc
      Internal.boundaryVariation F C a b =
          Internal.boundaryVariation F' C' (a-c) (b-c) := by
            simpa only [F',C'] using hVariationEq.symm
      _ = ENNReal.ofReal V := by
        simpa only [F',C'] using hVariation'.2
  have hSqrt :
      Real.sqrt (Internal.intrinsicBoundaryEnergy F C b) ≤
        Real.sqrt (Internal.intrinsicBoundaryEnergy F C a) +
          Real.sqrt (C.radius/2)*V := by
    calc
      Real.sqrt (Internal.intrinsicBoundaryEnergy F C b) =
          Real.sqrt (Internal.intrinsicBoundaryEnergy F' C' (b-c)) := by
            rw [intrinsicBoundaryEnergy_translatedCylinder c F C b] <;> rfl
      _ ≤ Real.sqrt (Internal.intrinsicBoundaryEnergy F' C' (a-c)) +
          Real.sqrt (C'.radius/2)*V := by
            simpa only [F',C'] using hSqrt'
      _ = Real.sqrt (Internal.intrinsicBoundaryEnergy F C a) +
          Real.sqrt (C.radius/2)*V := by
            rw [intrinsicBoundaryEnergy_translatedCylinder c F C a] <;> rfl
  have hRecurrence :
      (Internal.boundaryDuration F C a b = H*C.radius →
        Internal.intrinsicBoundaryEnergy F C b ≤
          q*Internal.intrinsicBoundaryEnergy F C a + Cwork*C.radius*V^2) := by
    intro hDuration
    have hDuration' :
        Internal.boundaryDuration F' C' (a-c) (b-c) = H*C'.radius := by
      calc
        Internal.boundaryDuration F' C' (a-c) (b-c) =
            Internal.boundaryDuration F C a b := by
              simpa only [F',C'] using boundaryDuration_translatedCylinder c F C hab
        _ = H*C.radius := hDuration
        _ = H*C'.radius := by rfl
    have hRec := hRecurrence' hDuration'
    calc
      Internal.intrinsicBoundaryEnergy F C b =
          Internal.intrinsicBoundaryEnergy F' C' (b-c) := by
            rw [intrinsicBoundaryEnergy_translatedCylinder c F C b] <;> rfl
      _ ≤ q*Internal.intrinsicBoundaryEnergy F' C' (a-c) +
          Cwork*C'.radius*V^2 := by simpa only [F',C'] using hRec
      _ = q*Internal.intrinsicBoundaryEnergy F C a + Cwork*C.radius*V^2 := by
            rw [intrinsicBoundaryEnergy_translatedCylinder c F C a] <;> rfl
  exact ⟨V,hVariation,hRecurrence,hSqrt⟩

end ExtensionPrinciple.Proofs
