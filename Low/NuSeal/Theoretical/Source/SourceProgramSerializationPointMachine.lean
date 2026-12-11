import Theoretical.Source.SourceProgramSerializationPoint
import Theoretical.Source.SourceProgramSerializationResources

/-!
# Ordinary-bit polynomial machine for the exact original point serialization

This machine is fixed by the public security parameter before the point word.
Its output is the literal originalDescription, at exactly the source branch's
capacity. The proof includes actual execution steps and full serialized control.
It does not yet construct the source/hash/mask serialization branch.
-/
namespace NuSeal.SourceProgramSerialization
open NandArithmetic UniversalNand WrapperResources SourceEncoding

attribute [local irreducible] pointGenerator pointDescriptor

noncomputable def originalPointMachine (N : Nat) (hN : 16 ≤ N) : Turing.FinTM2 :=
  NandTM2Framing.circuitMachine
    (pointGenerator (SourcePaddingCircuit.originalLength N hN)
      (SourcePaddingCircuit.originalCapacity N hN) ⟨0, originalLength_pos N hN⟩)

/-- An actual run on raw point bits; no serialized program is an input. -/
noncomputable def originalPointOutputs (N : Nat) (hN : 16 ≤ N)
    (x : Fin (SourcePaddingCircuit.originalLength N hN) → Bool) :
    Turing.TM2OutputsInTime (originalPointMachine N hN) (List.ofFn x)
      (some (List.ofFn (SourcePaddingCircuit.originalDescription N hN
        (.point (fun i => boolToBit (x i))))))
      (NandTM2Framing.totalClock
        (pointGenerator (SourcePaddingCircuit.originalLength N hN)
          (SourcePaddingCircuit.originalCapacity N hN) ⟨0, originalLength_pos N hN⟩)) := by
  have h := NandTM2Framing.outputsInExactTime
    (pointGenerator (SourcePaddingCircuit.originalLength N hN)
      (SourcePaddingCircuit.originalCapacity N hN) ⟨0, originalLength_pos N hN⟩) x
  rw [pointGenerator_originalDescription] at h
  exact h

/-- Uniform polynomial bounds on actual runs and complete finite control.
Uniform generation of the public-N machine family remains a separate issue. -/
theorem originalPointMachine_family_implementation :
    ∃ clock control : Monomial, ∀ N (hN : 16 ≤ N),
      (ConcreteFramedVerifierTM2.controlBits
        (pointGenerator (SourcePaddingCircuit.originalLength N hN)
          (SourcePaddingCircuit.originalCapacity N hN) ⟨0, originalLength_pos N hN⟩)).length ≤
        control.eval N ∧
      ∀ x : Fin (SourcePaddingCircuit.originalLength N hN) → Bool,
        Nonempty (Turing.TM2OutputsInTime (originalPointMachine N hN)
          (List.ofFn x)
          (some (List.ofFn (SourcePaddingCircuit.originalDescription N hN
            (.point (fun i => boolToBit (x i)))))) (clock.eval N)) := by
  obtain ⟨clock, hc⟩ := pointClockBound_polynomiallyBounded sourceFamilyLength sourceFamilyCapacity
    sourceFamilyLength_polynomiallyBounded sourceFamilyCapacity_polynomiallyBounded
  obtain ⟨control, hd⟩ := pointControlBound_polynomiallyBounded sourceFamilyLength sourceFamilyCapacity
    sourceFamilyLength_polynomiallyBounded sourceFamilyCapacity_polynomiallyBounded
  refine ⟨clock, control, fun N hN => ?_⟩
  have hcN := hc N
  have hdN := hd N
  simp only [sourceFamilyLength, sourceFamilyCapacity, dite_eq_left hN] at hcN hdN
  refine ⟨(pointGenerator_control_le _ _ _).trans hdN, fun x => ?_⟩
  refine ⟨{ toEvalsTo := (originalPointOutputs N hN x).toEvalsTo
            steps_le_m := ?_ }⟩
  exact (originalPointOutputs N hN x).steps_le_m.trans
    ((pointGenerator_clock_le _ _ _).trans hcN)

end NuSeal.SourceProgramSerialization
