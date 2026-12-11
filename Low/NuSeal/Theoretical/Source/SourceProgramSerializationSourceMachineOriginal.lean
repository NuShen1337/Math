import Theoretical.Source.SourceProgramSerializationSourceMachine

/-! # Exact source serialization at the original generated public parameters -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
namespace NuSeal.SourceProgramSerialization
open NandArithmetic UniversalNand SourceEncoding WrapperResources NandMachineFamilyResources
attribute [local irreducible] sourceGenerator compactSourceGenerator ordinarySourceTemplate
  Template.generator paddingGenerator
  SourceEncoding.bitLength SourcePaddingCircuit.description
  SourcePaddingCircuit.capacity
  compactSourceDataBits generatedSourceParameters

/-- No source data is supplied when selecting this original-parameter machine. -/
noncomputable def originalSourceMachine (N : Nat) (hN : 16 ≤ N) : Turing.FinTM2 :=
  compactSourceMachine (N^2) 256 (N^2) (generatedSourceParameters N hN).radius
    (generatedSourceParameters N hN).scale

/-- Full original source construction with binary menu, exact original iO input,
actual polynomial execution and complete polynomial control. -/
theorem originalSourceMachine_family_implementation :
    ∃ clock control : Monomial, ∀ N (hN : 16 ≤ N),
      (ConcreteFramedVerifierTM2.controlBits
        (compactSourceGenerator (N^2) 256 (N^2) (generatedSourceParameters N hN).radius
          (generatedSourceParameters N hN).scale)).length ≤ control.eval N ∧
      ∀ (a : SourcePaddingCircuit.originalInstance N)
        (h : IsolationOutcome (SourcePaddingCircuit.originalLength N hN))
        (eta : BinaryWord (SourcePaddingCircuit.originalLength N hN)),
        Nonempty (Turing.TM2OutputsInTime (originalSourceMachine N hN)
          (List.ofFn (compactSourceDataBits a h eta))
          (some (List.ofFn (SourcePaddingCircuit.originalDescription N hN (.source a h eta))))
          (clock.eval N)) := by
  obtain ⟨clock, control, hh⟩ := compactSourceMachine_family_implementation
    (fun N => N^2) (fun _ => 256) (fun N => N^2) sourceFamilyRadius sourceFamilyScale
    sourceRows_polynomiallyBounded (polynomiallyBounded_const 256)
    sourceRows_polynomiallyBounded sourceFamilyMagnitude_polynomiallyBounded
  refine ⟨clock, control, fun N hN => ?_⟩
  let P (B F : Nat) : Prop :=
    (ConcreteFramedVerifierTM2.controlBits
      (compactSourceGenerator (N^2) 256 (N^2) B F)).length ≤ control.eval N ∧
    ∀ (a : SourcePaddingCircuit.Instance (N^2) (N^2))
      (h : IsolationOutcome (SourceEncoding.bitLength (N^2) 256 B))
      (eta : BinaryWord (SourceEncoding.bitLength (N^2) 256 B)),
      Nonempty (Turing.TM2OutputsInTime (compactSourceMachine (N^2) 256 (N^2) B F)
        (List.ofFn (compactSourceDataBits a h eta))
        (some (List.ofFn (SourcePaddingCircuit.description B F (.source a h eta))))
        (clock.eval N))
  have hB : sourceFamilyRadius N = (generatedSourceParameters N hN).radius := by
    unfold sourceFamilyRadius
    exact dite_eq_left hN
  have hF : sourceFamilyScale N = (generatedSourceParameters N hN).scale := by
    unfold sourceFamilyScale
    exact dite_eq_left hN
  have h : P (sourceFamilyRadius N) (sourceFamilyScale N) := hh N
  exact (congrArg₂ P hB hF).mp h

end NuSeal.SourceProgramSerialization
