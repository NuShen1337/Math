import Theoretical.Circuits.EncodedKEEncryptionCircuit
import Theoretical.Circuits.EncodedOracleDAGGuard

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Reconstructed complete KE encryption DAG. Its final input bit disables all
primitive sites, including the fresh-tape sampler. Primitive interpretation is
relative only; no efficiency or quantum-admission assumption is introduced. -/
namespace NuSeal.EncodedKEEncryption
open NandArithmetic GarblingCircuit FiniteRealLaw
abbrev publicLength (Lw known keyWidth : Nat) := 1+(Lw*keyWidth+known)
def publicSeed (Lw known keyWidth : Nat) : Fin (publicLength Lw known keyWidth) :=
  ⟨0, by unfold publicLength; omega⟩
def publicInput {Lw known keyWidth : Nat} (enabled : Bool) (keys : Fin Lw → Bits keyWidth)
    (knownInput : Bits known) : Bits (publicLength Lw known keyWidth) :=
  Fin.append (fun _ : Fin 1 => enabled)
    (Fin.append (fun p => keys (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) knownInput)
def sampleWires (Lw known r keyWidth : Nat) : Fin (inputLength Lw known r keyWidth) →
    Fin (publicLength Lw known keyWidth+freshLength (Lw+known) r) :=
  Fin.append (fun i : Fin 1 => (i.castAdd (Lw*keyWidth+known)).castAdd (freshLength (Lw+known) r))
    (Fin.append (fun i : Fin (Lw*keyWidth) => ((i.castAdd known).natAdd 1).castAdd (freshLength (Lw+known) r))
      (Fin.append (fun i : Fin known => ((i.natAdd (Lw*keyWidth)).natAdd 1).castAdd (freshLength (Lw+known) r))
        (fun i => i.natAdd (publicLength Lw known keyWidth))))
def sampleCircuit (Lw known r k fg cg keyWidth codeWidth responseWidth : Nat) :
    EncodedOracleDAG.Circuit (encryptionSignature Lw known r k fg cg keyWidth codeWidth responseWidth)
      (publicLength Lw known keyWidth) (inputLength Lw known r keyWidth) :=
  (callRetain (σ := encryptionSignature Lw known r k fg cg keyWidth codeWidth responseWidth)
    .fairBits Fin.elim0 (publicSeed Lw known keyWidth)).mapOutput (sampleWires Lw known r keyWidth)
theorem sampleWires_exact {Lw known r keyWidth : Nat} (enabled : Bool)
    (keys : Fin Lw → Bits keyWidth) (knownInput : Bits known) (raw : Bits (freshLength (Lw+known) r)) :
    Fin.append (publicInput enabled keys knownInput) raw ∘ sampleWires Lw known r keyWidth =
      encodeInput enabled keys knownInput raw := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [sampleWires, publicInput, encodeInput]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [sampleWires, publicInput, encodeInput]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp [sampleWires, publicInput, encodeInput]
/-- One uniform-tape slot represents exactly width independent fair bits. -/
theorem fairBits_exact (width : Nat) : uniform (Bits width) = (uniform Bool).iid width := uniform_pi
theorem sampleCircuit_eval {Lw known r k fg cg keyWidth codeWidth responseWidth : Nat}
    {RT ST : Type*} [Fintype ST] [Nonempty ST]
    (outer : TwoMessageOT RT ST (Bits keyWidth) (Bits responseWidth))
    (gcIO : Bits (gcWidth Lw known r k fg cg) → FiniteRealLaw (Bits codeWidth))
    (keys : Fin Lw → Bits keyWidth) (knownInput : Bits known) :
    (sampleCircuit Lw known r k fg cg keyWidth codeWidth responseWidth).eval
      (primitiveSemantics outer gcIO) (publicInput true keys knownInput) =
        (uniform (Bits (freshLength (Lw+known) r))).map (encodeInput true keys knownInput) := by
  apply eq_of_expect_eq
  intro test
  simp only [sampleCircuit, EncodedOracleDAG.Circuit.eval_mapOutput, callRetain_eval, expect_map]
  have he : publicInput true keys knownInput (publicSeed Lw known keyWidth) = true := by
    simp [publicInput, publicSeed, Fin.append, Fin.addCases]
  rw [he]
  change (uniform (Bits (freshLength (Lw+known) r))).expect _ = _
  apply expect_congr
  intro raw
  rw [sampleWires_exact]
def encryptionCircuitBase {Lw known r k fg cg keyWidth codeWidth responseWidth : Nat}
    (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg) :
    EncodedOracleDAG.Circuit (encryptionSignature Lw known r k fg cg keyWidth codeWidth responseWidth)
      (publicLength Lw known keyWidth) (ciphertextLength Lw known r codeWidth responseWidth) :=
  (sampleCircuit Lw known r k fg cg keyWidth codeWidth responseWidth).comp (conditionalCircuit f c)
def encryptionCircuit {Lw known r k fg cg keyWidth codeWidth responseWidth : Nat}
    (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg) :
    EncodedOracleDAG.Circuit (encryptionSignature Lw known r k fg cg keyWidth codeWidth responseWidth)
      (publicLength Lw known keyWidth+1) (ciphertextLength Lw known r codeWidth responseWidth) :=
  (encryptionCircuitBase f c).guard
def guardedInput {Lw known keyWidth : Nat} (enabled : Bool)
    (keys : Fin Lw → Bits keyWidth) (knownInput : Bits known) : Bits (publicLength Lw known keyWidth+1) :=
  EncodedOracleDAG.appendBit (publicInput true keys knownInput) enabled

theorem encryptionCircuit_disabled {Lw known r k fg cg keyWidth codeWidth responseWidth : Nat}
    (sem : EncodedOracleDAG.Semantics (encryptionSignature Lw known r k fg cg keyWidth codeWidth responseWidth))
    (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg)
    (keys : Fin Lw → Bits keyWidth) (knownInput : Bits known)
    (s : ((encryptionCircuit f c).execute sem (guardedInput false keys knownInput)).Space) :
    ((encryptionCircuit f c).execute sem (guardedInput false keys knownInput)).events s = [] :=
  EncodedOracleDAG.Circuit.guard_execute_false_events sem _ _ s
@[simp] theorem readMask_encodeInput {Lw known r keyWidth : Nat} (enabled : Bool)
    (keys : Fin Lw → Bits keyWidth) (knownInput : Bits known) (raw : Bits (freshLength (Lw+known) r)) :
    readMask (encodeInput enabled keys knownInput raw) = EncodedKEEncryptionLaw.freshMask raw := by
  funext i; simp [readMask, encodeInput, maskSlot, freshSlot, EncodedKEEncryptionLaw.freshMask]
@[simp] theorem readTapes_encodeInput {Lw known r keyWidth : Nat} (enabled : Bool)
    (keys : Fin Lw → Bits keyWidth) (knownInput : Bits known) (raw : Bits (freshLength (Lw+known) r)) :
    readTapes (encodeInput enabled keys knownInput raw) = EncodedKEEncryptionLaw.freshTapes raw := by
  funext i b j
  simp [readTapes, encodeInput, tapeSlot, freshSlot, EncodedKEEncryptionLaw.freshTapes]
theorem encryptionCircuit_exact {Lw known r k fg cg keyWidth codeWidth responseWidth : Nat}
    {RT ST : Type*} [Fintype ST] [Nonempty ST]
    (outer : TwoMessageOT RT ST (Bits keyWidth) (Bits responseWidth))
    (gcIO : Bits (gcWidth Lw known r k fg cg) → FiniteRealLaw (Bits codeWidth))
    (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg)
    (keys : Fin Lw → Bits keyWidth) (knownInput : Bits known) :
    (encryptionCircuit f c).eval (primitiveSemantics outer gcIO) (guardedInput true keys knownInput) =
      (KE.encryptionLaw outer (first f) (fun p => gcIO (description (optionCode f p))) c keys knownInput).map encodeCiphertext := by
  rw [encryptionCircuit, guardedInput, EncodedOracleDAG.Circuit.guard_eval_true,
    encryptionCircuitBase, EncodedOracleDAG.Circuit.eval_comp, sampleCircuit_eval]
  rw [← EncodedKEEncryptionLaw.encryptionLaw_rawTape outer (first f)
    (fun p => gcIO (description (optionCode f p))) c keys knownInput]
  apply eq_of_expect_eq
  intro test
  simp only [expect_bind, expect_map]
  apply expect_congr
  intro raw
  rw [conditionalCircuit_exact outer gcIO f c _ (by simp [encodeInput, seed, Fin.append, Fin.addCases])]
  simp only [readKeys_encodeInput, readKnown_encodeInput, readMask_encodeInput, readTapes_encodeInput, expect_map]
end NuSeal.EncodedKEEncryption
