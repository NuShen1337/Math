import Theoretical.Encryption.Encoded.EncodedOriginalPublicPreprocessing
import Theoretical.Circuits.ConstructedPublicTestCircuit

-- Lean 4.35 compatibility: retain the prior definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! The actual final NAND verifier reads the unchanged full original public
encoding and the actual sample table. It computes Comp, counts, and checks the
raw relation; no precomputed statement or semantic Good bit is supplied. -/
noncomputable section
namespace NuSeal.EncodedOriginalPublicTest
open NandArithmetic EncodedOriginalPayload EncodedOriginalPublicPreprocessing

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m)
  (N payloadLength keyWidth n : Nat)

abbrev tableWidth := (CompiledPublicData.length g N+2)*n
abbrev inputWidth := originalPublicWidth g N keyWidth+tableWidth g N n
abbrev Samples := Fin (CompiledPublicData.length g N+2) → Fin n → Bool

def inputWire : Fin (ConstructedPublicTestCircuit.inputLength g N n) →
    Fin (inputWidth g N keyWidth n) :=
  Fin.addCases
    (fun i => (originalCompilerInputWire g N keyWidth i).castAdd (tableWidth g N n))
    (fun i => i.natAdd (originalPublicWidth g N keyWidth))

def rawInput (p : OriginalPublic g N keyWidth) (table : Samples g N n) :
    Bits (inputWidth g N keyWidth n) :=
  Fin.append (encodeOriginalPublic g N keyWidth p) (CountExtractorCircuit.flatten table)

theorem inputWire_rawInput (p : OriginalPublic g N keyWidth) (table : Samples g N n) :
    rawInput g N keyWidth n p table ∘ inputWire g N keyWidth n =
      ConstructedPublicTestCircuit.rawInputs g N n p.1.1 p.1.2.1 table := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [rawInput,inputWire,Function.comp_apply,Fin.addCases_left,Fin.append_left,
      ConstructedPublicTestCircuit.rawInputs]
    exact congrFun (originalCompilerInputWire_encode g N keyWidth p) j
  · simp [rawInput,inputWire,ConstructedPublicTestCircuit.rawInputs]

def circuit (hn : 0<n) : Circuit (inputWidth g N keyWidth n) 1 :=
  (ConstructedPublicTestCircuit.circuit g N payloadLength n hn).relabel
    (inputWire g N keyWidth n)

/-- Every actual public sample, including every bad-key or noisy branch, has
the original executable relation-check output. -/
theorem circuit_eval (hn : 0<n) (p : OriginalPublic g N keyWidth) (table : Samples g N n) :
    (circuit g N payloadLength keyWidth n hn).eval (rawInput g N keyWidth n p table) 0 =
      ConcretePublicModel.verify g N p (countExtractor table) := by
  rw [circuit,Circuit.eval_relabel,inputWire_rawInput,
    ConstructedPublicTestCircuit.circuit_rawInputs_eval]
  rfl

theorem circuit_gates (hn : 0<n) :
    (circuit g N payloadLength keyWidth n hn).gates =
      (CompilerCompAssembly.statementCircuit g N payloadLength).gates+
        (CountVerifierCircuit.circuit (CompiledPublicStatement.fixedLayout g N)
          (CompiledPublicStatement.fixedKappa g N payloadLength) n hn).gates := by
  rw [circuit,Circuit.gates_relabel,ConstructedPublicTestCircuit.circuit_gates]

end NuSeal.EncodedOriginalPublicTest
