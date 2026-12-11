import Theoretical.Source.SourceProgramSerializationProgramMachine

/-! # One original-N machine serializing either exact original compiler branch -/
set_option maxHeartbeats 1000000
namespace NuSeal.SourceProgramSerialization
open NandArithmetic UniversalNand SourceEncoding WrapperResources NandMachineFamilyResources
attribute [local irreducible] programGenerator compactSourceGenerator sourceGenerator
  ordinarySourceTemplate Template.generator paddingGenerator

noncomputable def originalProgramMachine (N : Nat) (hN : 16 ≤ N) : Turing.FinTM2 :=
  programMachine (N^2) 256 (N^2) (generatedSourceParameters N hN).radius
    (generatedSourceParameters N hN).scale

/-- The public machine is fixed before branch, matrix, full hash tape, binary
menu, mask, or unrestricted point. Its output is the exact original endpoint. -/
theorem originalProgramMachine_family_implementation :
    ∃ clock control : Monomial, ∀ N (hN : 16 ≤ N),
      (ConcreteFramedVerifierTM2.controlBits
        (programGenerator (N^2) 256 (N^2) (generatedSourceParameters N hN).radius
          (generatedSourceParameters N hN).scale)).length ≤ control.eval N ∧
      ∀ p : SourceProgram (SourcePaddingCircuit.originalInstance N)
        (SourcePaddingCircuit.originalLength N hN),
        Nonempty (Turing.TM2OutputsInTime (originalProgramMachine N hN)
          (List.ofFn (programBits p)) (some (List.ofFn (SourcePaddingCircuit.originalDescription N hN p)))
          (clock.eval N)) := by
  obtain ⟨clock, control, hh⟩ := programMachine_family_implementation
    (fun N => N^2) (fun _ => 256) (fun N => N^2) sourceFamilyRadius sourceFamilyScale
    sourceRows_polynomiallyBounded (polynomiallyBounded_const 256)
    sourceRows_polynomiallyBounded sourceFamilyMagnitude_polynomiallyBounded
  refine ⟨clock, control, fun N hN => ?_⟩
  let P (B F : Nat) : Prop :=
    (ConcreteFramedVerifierTM2.controlBits (programGenerator (N^2) 256 (N^2) B F)).length ≤ control.eval N ∧
    ∀ p : SourceProgram (SourcePaddingCircuit.Instance (N^2) (N^2))
      (SourceEncoding.bitLength (N^2) 256 B),
      Nonempty (Turing.TM2OutputsInTime (programMachine (N^2) 256 (N^2) B F)
        (List.ofFn (programBits p)) (some (List.ofFn (SourcePaddingCircuit.description B F p))) (clock.eval N))
  have hR : sourceFamilyRadius N = (generatedSourceParameters N hN).radius := by
    unfold sourceFamilyRadius
    rw [dite_eq_left hN]
  have hF : sourceFamilyScale N = (generatedSourceParameters N hN).scale := by
    unfold sourceFamilyScale
    rw [dite_eq_left hN]
  have hbase : P (sourceFamilyRadius N) (sourceFamilyScale N) := hh N
  have hfinal : P (generatedSourceParameters N hN).radius (generatedSourceParameters N hN).scale :=
    Eq.mp (congrArg₂ P hR hF) hbase
  exact hfinal

end NuSeal.SourceProgramSerialization
