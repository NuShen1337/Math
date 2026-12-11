import Theoretical.Source.SourceProgramSerializationTemplateGenerator
import Theoretical.Source.SourceProgramSerializationRecordPadding
import Theoretical.Source.SourceProgramSerializationSourceTemplate
import Theoretical.Source.SourcePaddingCircuitOriginal

/-!
# Literal original source-program generation from ordinary dynamic bits

This is an actual NAND circuit built before the source matrix, full affine
hash tape, menu selection, and mask. The executed compositional assembler
compacts the original data-dependent gates and emits the exact pre-existing
originalDescription. Both branches keep the original common capacity.
-/
namespace NuSeal.SourceProgramSerialization
open NandArithmetic UniversalNand SourceEncoding

/-- No source/hash/mask value occurs in the generator's circuit parameters. -/
def sourceGenerator (r d t B F : Nat) :
    Circuit (sourceDataLength r t (SourceEncoding.bitLength r d B))
      (SourcePaddingCircuit.descriptorLength r d t B) :=
  ((ordinarySourceTemplate r d t B F).generator
    (sourceDataSeed r t (SourceEncoding.bitLength r d B))).comp
      (paddingGenerator (SourceEncoding.bitLength r d B+2)
        (ordinarySourceTemplate r d t B F).capacity (SourcePaddingCircuit.capacity r d t B))

/-- The exact source compiler descriptor, including every original gate and pad. -/
theorem sourceGenerator_description {r d t : Nat} (B F : Nat)
    (a : SourcePaddingCircuit.Instance r t)
    (h : IsolationOutcome (SourceEncoding.bitLength r d B))
    (eta : BinaryWord (SourceEncoding.bitLength r d B)) :
    (sourceGenerator r d t B F).eval (sourceDataBits a h eta) =
      SourcePaddingCircuit.description B F (.source a h eta) := by
  rw [sourceGenerator, Circuit.eval_comp, Template.generator_eval, ordinarySourceTemplate_exact]
  apply paddingGenerator_source B F _ (.source a h eta)
  have hc := (ordinarySourceTemplate r d t B F).evalTemplate_gates_le (sourceDataBits a h eta)
  rw [ordinarySourceTemplate_exact] at hc
  exact hc

/-- Literal equality at the original generated parameters, with no new iO input. -/
theorem sourceGenerator_originalDescription (N : Nat) (hN : 16 ≤ N)
    (a : SourcePaddingCircuit.originalInstance N)
    (h : IsolationOutcome (SourcePaddingCircuit.originalLength N hN))
    (eta : BinaryWord (SourcePaddingCircuit.originalLength N hN)) :
    (sourceGenerator (N^2) 256 (N^2) (generatedSourceParameters N hN).radius
      (generatedSourceParameters N hN).scale).eval (sourceDataBits a h eta) =
      SourcePaddingCircuit.originalDescription N hN (.source a h eta) :=
  sourceGenerator_description (r := N^2) (d := 256) (t := N^2)
    (generatedSourceParameters N hN).radius (generatedSourceParameters N hN).scale a h eta

/-- One actual ordinary-bit machine, fixed entirely by public dimensions. -/
def sourceMachine (r d t B F : Nat) : Turing.FinTM2 :=
  NandTM2Framing.circuitMachine (sourceGenerator r d t B F)

def sourceOutputs (r d t B F : Nat)
    (a : SourcePaddingCircuit.Instance r t)
    (h : IsolationOutcome (SourceEncoding.bitLength r d B))
    (eta : BinaryWord (SourceEncoding.bitLength r d B)) :
    Turing.TM2OutputsInTime (sourceMachine r d t B F) (List.ofFn (sourceDataBits a h eta))
      (some (List.ofFn (SourcePaddingCircuit.description B F (.source a h eta))))
      (NandTM2Framing.totalClock (sourceGenerator r d t B F)) := by
  have hr := NandTM2Framing.outputsInExactTime (sourceGenerator r d t B F) (sourceDataBits a h eta)
  rw [sourceGenerator_description] at hr
  exact hr

end NuSeal.SourceProgramSerialization
