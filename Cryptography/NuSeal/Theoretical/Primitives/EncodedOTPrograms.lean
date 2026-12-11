import Theoretical.Circuits.CircuitOT
import Theoretical.Primitives.ReceiverHybrids
import Theoretical.Primitives.EncodedKEEncryptionPrimitives
import Theoretical.Transfer.Quantum.QuantumOracleBackendClassical

/-!
# Honest OT algorithm data and their exact backend laws

The three algorithms are actual NAND circuits on canonical bit inputs. The
original perfect-functionality hypothesis is used only to package those
algorithms as `TwoMessageOT`, whose interface already contains correctness.
Neither receiver nor sender security, nor an equality to an opaque target
kernel, is supplied by this representation. Backend laws follow from code.
-/
set_option backward.isDefEq.respectTransparency false

namespace NuSeal.EncodedOTPrograms
open EncodedOracleDAG FiniteRealLaw

/-- Fixed-width classical honest algorithms, with explicit complete fair tapes. -/
structure Programs (r s keyWidth responseWidth : Nat) where
  firstCircuit : NandArithmetic.Circuit (1 + r) keyWidth
  senderCircuit : NandArithmetic.Circuit ((keyWidth + 2) + s) responseWidth
  decoderCircuit : NandArithmetic.Circuit (1 + (r + responseWidth)) 1

def firstInput {r : Nat} (choice : Bool) (tape : Bits r) : Bits (1 + r) :=
  Fin.append (fun _ : Fin 1 => choice) tape

def decoderInput {r responseWidth : Nat} (choice : Bool) (tape : Bits r)
    (response : Bits responseWidth) : Bits (1 + (r + responseWidth)) :=
  Fin.append (fun _ : Fin 1 => choice) (Fin.append tape response)

def decoderChoice {r responseWidth : Nat} (args : Bits (1 + (r + responseWidth))) : Bool :=
  args ((0 : Fin 1).castAdd (r + responseWidth))

def decoderTape {r responseWidth : Nat} (args : Bits (1 + (r + responseWidth))) : Bits r :=
  fun i => args ((i.castAdd responseWidth).natAdd 1)

def decoderResponse {r responseWidth : Nat}
    (args : Bits (1 + (r + responseWidth))) : Bits responseWidth :=
  fun i => args ((i.natAdd r).natAdd 1)

@[simp] theorem decoderInput_unpack {r responseWidth : Nat}
    (args : Bits (1 + (r + responseWidth))) :
    decoderInput (decoderChoice args) (decoderTape args) (decoderResponse args) = args := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Subsingleton.elim j 0]
    simp [decoderInput, decoderChoice]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [decoderInput, decoderTape, decoderResponse]

def senderKey {keyWidth : Nat} (args : Bits (keyWidth + 2)) : Bits keyWidth :=
  fun i => args (i.castAdd 2)

def senderPayload {keyWidth : Nat} (args : Bits (keyWidth + 2)) : Bool → Bool :=
  fun b => args ((if b then (1 : Fin 2) else 0).natAdd keyWidth)

@[simp] theorem senderInput_unpack {keyWidth : Nat} (args : Bits (keyWidth + 2)) :
    EncodedKEEncryption.senderInput (senderKey args) (senderPayload args) = args := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [EncodedKEEncryption.senderInput, senderKey]
  · fin_cases j <;> simp [EncodedKEEncryption.senderInput, senderPayload]

namespace Programs
variable {r s keyWidth responseWidth : Nat}

def first (p : Programs r s keyWidth responseWidth) (choice : Bool) (tape : Bits r) :
    Bits keyWidth := p.firstCircuit.eval (firstInput choice tape)

def send (p : Programs r s keyWidth responseWidth) (key : Bits keyWidth)
    (payload : Bool → Bool) (tape : Bits s) : Bits responseWidth :=
  p.senderCircuit.eval (Fin.append (EncodedKEEncryption.senderInput key payload) tape)

def decode (p : Programs r s keyWidth responseWidth) (choice : Bool) (tape : Bits r)
    (response : Bits responseWidth) : Bool :=
  p.decoderCircuit.eval (decoderInput choice tape response) 0

/-- Precisely the functionality obligation already present in `TwoMessageOT`. -/
def Correct (p : Programs r s keyWidth responseWidth) : Prop :=
  ∀ choice receiver payload sender,
    p.decode choice receiver (p.send (p.first choice receiver) payload sender) = payload choice

def toOT (p : Programs r s keyWidth responseWidth) (hcorrect : p.Correct) :
    TwoMessageOT (Bits r) (Bits s) (Bits keyWidth) (Bits responseWidth) where
  first := p.first
  send := p.send
  decode := p.decode
  correct := hcorrect

/-- The very same first NAND graph, bounded by its actual number of gates. -/
def boundedFirst (p : Programs r s keyWidth responseWidth) :
    GarblingCircuit.Bounded (1 + r) keyWidth p.firstCircuit.gates :=
  ⟨p.firstCircuit, Nat.le_refl _⟩

def toCircuitOT (p : Programs r s keyWidth responseWidth) (hcorrect : p.Correct) :
    CircuitOT r keyWidth p.firstCircuit.gates (Bits s) (Bits responseWidth) where
  firstCircuit := p.boundedFirst
  send := p.send
  decode := p.decode
  correct := hcorrect

@[simp] theorem toCircuitOT_toOT (p : Programs r s keyWidth responseWidth)
    (hcorrect : p.Correct) : (p.toCircuitOT hcorrect).toOT = p.toOT hcorrect := rfl

@[simp] theorem boundedFirst_first (p : Programs r s keyWidth responseWidth) :
    GarblingCircuit.first p.boundedFirst = p.first := rfl

def receiverClassical (p : Programs r s keyWidth responseWidth) :
    ClassicalOracleBackend.Primitive 1 keyWidth := ⟨r, p.firstCircuit⟩

def senderClassical (p : Programs r s keyWidth responseWidth) :
    ClassicalOracleBackend.Primitive (keyWidth + 2) responseWidth := ⟨s, p.senderCircuit⟩

def decoderClassical (p : Programs r s keyWidth responseWidth) :
    ClassicalOracleBackend.Primitive (1 + (r + responseWidth)) 1 :=
  ⟨0, p.decoderCircuit.relabel (Fin.castAdd 0)⟩

@[simp] theorem receiverClassical_run (p : Programs r s keyWidth responseWidth)
    (args : Bits 1) (tape : Bits r) :
    p.receiverClassical.run args tape = p.first (args 0) tape := by
  have h : args = fun _ : Fin 1 => args 0 := funext (fun i => congrArg args (Subsingleton.elim i 0))
  exact congrArg (fun x : Bits 1 => p.firstCircuit.eval (Fin.append x tape)) h

@[simp] theorem senderClassical_run (p : Programs r s keyWidth responseWidth)
    (args : Bits (keyWidth + 2)) (tape : Bits s) :
    p.senderClassical.run args tape = p.send (senderKey args) (senderPayload args) tape := by
  simp [senderClassical, ClassicalOracleBackend.Primitive.run, send]

@[simp] theorem decoderClassical_run (p : Programs r s keyWidth responseWidth)
    (args : Bits (1 + (r + responseWidth))) (tape : Bits 0) :
    p.decoderClassical.run args tape = p.decoderCircuit.eval args := by
  change (p.decoderCircuit.relabel (Fin.castAdd 0)).eval (Fin.append args tape) = _
  rw [NandArithmetic.Circuit.eval_relabel]
  have h : (Fin.append args tape) ∘ Fin.castAdd 0 = args := by
    funext i
    exact Fin.append_left _ _ _
  rw [h]

/-- Exact original receiver law, on every one-bit raw argument. -/
theorem receiverClassical_law (p : Programs r s keyWidth responseWidth)
    (hcorrect : p.Correct) (args : Bits 1) :
    p.receiverClassical.law args = (p.toOT hcorrect).receiverLaw (args 0) := by
  change (uniform (Bits r)).map (p.receiverClassical.run args) =
    (uniform (Bits r)).map (p.first (args 0))
  congr 1
  funext tape
  exact p.receiverClassical_run args tape

/-- Exact original sender law, on every raw key/payload word. -/
theorem senderClassical_law (p : Programs r s keyWidth responseWidth)
    (hcorrect : p.Correct) (args : Bits (keyWidth + 2)) :
    p.senderClassical.law args =
      (p.toOT hcorrect).senderLaw (senderKey args) (senderPayload args) := by
  change (uniform (Bits s)).map (p.senderClassical.run args) =
    (uniform (Bits s)).map (p.send (senderKey args) (senderPayload args))
  congr 1
  funext tape
  exact p.senderClassical_run args tape

theorem decoderClassical_law (p : Programs r s keyWidth responseWidth)
    (args : Bits (1 + (r + responseWidth))) :
    p.decoderClassical.law args = pure (p.decoderCircuit.eval args) := by
  apply eq_of_expect_eq
  intro test
  simp [ClassicalOracleBackend.Primitive.law, expect_map, expect_pure, expect_const]

def receiverQuantum (p : Programs r s keyWidth responseWidth) :
    QuantumOracleBackend.Primitive 1 keyWidth :=
  QuantumOracleBackend.fromClassical p.receiverClassical

def senderQuantum (p : Programs r s keyWidth responseWidth) :
    QuantumOracleBackend.Primitive (keyWidth + 2) responseWidth :=
  QuantumOracleBackend.fromClassical p.senderClassical

def decoderQuantum (p : Programs r s keyWidth responseWidth) :
    QuantumOracleBackend.Primitive (1 + (r + responseWidth)) 1 :=
  QuantumOracleBackend.fromClassical p.decoderClassical

theorem receiverQuantum_law (p : Programs r s keyWidth responseWidth)
    (hcorrect : p.Correct) (args : Bits 1) :
    p.receiverQuantum.law args = (p.toOT hcorrect).receiverLaw (args 0) := by
  rw [receiverQuantum, QuantumOracleBackend.fromClassical_law, receiverClassical_law]

theorem senderQuantum_law (p : Programs r s keyWidth responseWidth)
    (hcorrect : p.Correct) (args : Bits (keyWidth + 2)) :
    p.senderQuantum.law args =
      (p.toOT hcorrect).senderLaw (senderKey args) (senderPayload args) := by
  rw [senderQuantum, QuantumOracleBackend.fromClassical_law, senderClassical_law]

theorem decoderQuantum_law (p : Programs r s keyWidth responseWidth)
    (args : Bits (1 + (r + responseWidth))) :
    p.decoderQuantum.law args = pure (p.decoderCircuit.eval args) := by
  rw [decoderQuantum, QuantumOracleBackend.fromClassical_law, decoderClassical_law]

theorem decoderQuantum_law_canonical (p : Programs r s keyWidth responseWidth)
    (hcorrect : p.Correct) (choice : Bool) (tape : Bits r) (response : Bits responseWidth) :
    p.decoderQuantum.law (decoderInput choice tape response) =
      pure (fun _ : Fin 1 => (p.toOT hcorrect).decode choice tape response) := by
  rw [decoderQuantum_law]
  congr 1
  funext i
  rw [Subsingleton.elim i 0]
  rfl

/-- Every raw decoder word is its canonical choice/tape/response packing. -/
theorem decoderQuantum_law_raw (p : Programs r s keyWidth responseWidth)
    (hcorrect : p.Correct) (args : Bits (1 + (r + responseWidth))) :
    p.decoderQuantum.law args =
      pure (fun _ : Fin 1 => (p.toOT hcorrect).decode
        (decoderChoice args) (decoderTape args) (decoderResponse args)) := by
  simpa only [decoderInput_unpack] using p.decoderQuantum_law_canonical hcorrect
    (decoderChoice args) (decoderTape args) (decoderResponse args)

end Programs

/-- A genuine set instruction supplies a constant even with no input or tape. -/
def constantBit (bit : Bool) : QuantumOracleBackend.Primitive 0 1 where
  classicalPrivate := 1
  quantumExtra := 0
  code := .cons ⟨.always, .set 0 bit⟩ .nil
  output := fun _ => 0

theorem constantBit_law (bit : Bool) (x : Bits 0) :
    (constantBit bit).law x = pure (fun _ : Fin 1 => bit) := by
  apply eq_of_expect_eq
  intro test
  rw [QuantumOracleBackend.Primitive.law_expectOutput, expect_pure]
  simp [constantBit, QuantumOracleBackend.Code.expectOutput_cons,
    QuantumOracleBackend.Code.expectOutput_nil,
    QuantumOracleBackend.Primitive.initial,
    QuantumOracleBackend.Instruction.branch, QuantumOracleBackend.Guard.eval,
    QuantumOracleBackend.Operation.branch, QuantumOracleBackend.deterministicBranch,
    QuantumOracleBackend.Configuration.zeroBranch, QuantumOracleBackend.mass_zeroState]
  congr 1

namespace Programs
variable {r s keyWidth responseWidth : Nat}

/-- One flat gate list first sets false, then runs the actual randomized receiver. -/
def receiverFirstQuantum (p : Programs r s keyWidth responseWidth) :
    QuantumOracleBackend.Primitive 0 keyWidth :=
  (constantBit false).flatSequence p.receiverQuantum

theorem receiverFirstQuantum_law (p : Programs r s keyWidth responseWidth)
    (hcorrect : p.Correct) (args : Bits 0) :
    p.receiverFirstQuantum.law args = (p.toOT hcorrect).receiverLaw false := by
  rw [receiverFirstQuantum, QuantumOracleBackend.Primitive.flatSequence_law,
    constantBit_law, FiniteRealLaw.pure_bind]
  exact p.receiverQuantum_law hcorrect _

/-- The KE primitive boundary uses precisely the key prefix and final two bits. -/
theorem senderQuantum_primitiveSemantics
    {freshWidth descriptorWidth codeWidth : Nat}
    (p : Programs r s keyWidth responseWidth) (hcorrect : p.Correct)
    (gcIO : Bits descriptorWidth → FiniteRealLaw (Bits codeWidth))
    (args : Bits (keyWidth + 2)) :
    p.senderQuantum.law args =
      EncodedKEEncryption.primitiveSemantics (freshWidth := freshWidth)
        (p.toOT hcorrect) gcIO .sender args :=
  p.senderQuantum_law hcorrect args

end Programs
end NuSeal.EncodedOTPrograms
