import Theoretical.Circuits.EncodedOracleDAGBundle
import Theoretical.Circuits.EncodedOracleDAGPrimitives
import Theoretical.Transfer.Encoded.EncodedCommonOracleEmbedding
import Theoretical.Circuits.NandBitVector
import Theoretical.Primitives.ReceiverHybrids

/-! # Actual receiver-hybrid challenge controller

The context is supplied as actual oracle-DAG syntax. Its private witness is used
only for first-message choices and one NAND-controlled challenge insertion. The
public test receives exactly the public prefix and key array. -/
noncomputable section
namespace NuSeal.EncodedReceiverChallenge
open EncodedOracleDAG FiniteRealLaw
open scoped BigOperators

/-- The accepted outer receiver primitive takes its actual runtime choice bit. -/
def receiverSignature (keyWidth : Nat) : Signature where
  Op := Unit
  finite := inferInstance
  inputArity := fun _ => 1
  outputArity := fun _ => keyWidth

def receiverSemantics {RT ST V : Type*} [Fintype RT] [Nonempty RT]
    {keyWidth : Nat} (outer : TwoMessageOT RT ST (Bits keyWidth) V) :
    Semantics (receiverSignature keyWidth) :=
  fun _ choice => (uniform RT).map (outer.first (choice ⟨0, by simp [receiverSignature]⟩))

def encodeContext {pubWidth length : Nat} (c : Bits pubWidth × Bits length) :
    Bits (pubWidth+length) := Fin.append c.1 c.2

def decodeContext {pubWidth length : Nat} (bits : Bits (pubWidth+length)) :
    Bits pubWidth × Bits length :=
  (fun i => bits (i.castAdd length), fun i => bits (i.natAdd pubWidth))

@[simp] theorem decodeContext_encode {pubWidth length : Nat} (c : Bits pubWidth × Bits length) :
    decodeContext (encodeContext c) = c := by
  rcases c with ⟨p,w⟩
  simp [decodeContext,encodeContext]

@[simp] theorem encodeContext_decode {pubWidth length : Nat} (x : Bits (pubWidth+length)) :
    encodeContext (decodeContext x) = x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [encodeContext,decodeContext]

def encodePublic {pubWidth length keyWidth : Nat}
    (p : Bits pubWidth × (Fin length → Bits keyWidth)) : Bits (pubWidth+length*keyWidth) :=
  Fin.append p.1 (Circuit.flattenBundle p.2)

variable (pubWidth length keyWidth : Nat)

/-- Private working layout: challenge, public prefix, private witness. -/
def workWidth : Nat := keyWidth+(pubWidth+length)

def witnessWire (i : Fin length) : Fin (workWidth pubWidth length keyWidth) :=
  (i.natAdd pubWidth).natAdd keyWidth

def workInput (challenge : Bits keyWidth) (c : Bits pubWidth × Bits length) :
    Bits (workWidth pubWidth length keyWidth) := Fin.append challenge (encodeContext c)

@[simp] theorem workInput_witness (challenge : Bits keyWidth) (c : Bits pubWidth × Bits length)
    (i : Fin length) : workInput pubWidth length keyWidth challenge c
      (witnessWire pubWidth length keyWidth i) = c.2 i := by
  simp [workInput,witnessWire,encodeContext]

/-- One unconditional genuine receiver call, with a static prefix replacement.
Two literal wires supply false and true; the witness itself remains runtime data. -/
def firstSlot (j i : Fin length) :
    Circuit (receiverSignature keyWidth) (workWidth pubWidth length keyWidth) keyWidth where
  wires := (workWidth pubWidth length keyWidth+1+1)+keyWidth
  program := .oracle (.const (.const (.inputs (workWidth pubWidth length keyWidth)) false) true) ()
    (fun _ => if i.val < j.val then (Fin.last (workWidth pubWidth length keyWidth)).castSucc
      else (witnessWire pubWidth length keyWidth i).castSucc.castSucc)
    (Fin.last (workWidth pubWidth length keyWidth+1))
  output := fun bit => bit.natAdd (workWidth pubWidth length keyWidth+1+1)

set_option backward.isDefEq.respectTransparency false in
theorem firstSlot_eval {RT ST V : Type*} [Fintype RT] [Nonempty RT]
    (outer : TwoMessageOT RT ST (Bits keyWidth) V) (j i : Fin length)
    (challenge : Bits keyWidth) (c : Bits pubWidth × Bits length) :
    (firstSlot pubWidth length keyWidth j i).eval (receiverSemantics outer)
      (workInput pubWidth length keyWidth challenge c) =
      (uniform RT).map (outer.first (ReceiverHybrids.Experiment.choices j.val c.2 i)) := by
  apply eq_of_expect_eq
  intro test
  simp only [firstSlot,Circuit.eval,Program.eval,expect_map,expect_bind,expect_pure,
    appendBit_new, ite_true, Fin.append_right, receiverSemantics]
  by_cases h : i.val < j.val
  · simp [h,ReceiverHybrids.Experiment.choices,workInput,encodeContext]
  · simp only [ReceiverHybrids.Experiment.choices,h,ite_false,appendBit_old,workInput_witness]

/-- All coordinates have separately fresh first-message calls. -/
def freshKeys (j : Fin length) :
    Circuit (receiverSignature keyWidth) (workWidth pubWidth length keyWidth) (length*keyWidth) :=
  Circuit.bundleCount (firstSlot pubWidth length keyWidth j)

/-- Full private work bits followed by all newly generated first messages. -/
def selectionWidth : Nat := workWidth pubWidth length keyWidth+length*keyWidth

def challengeWire (bit : Fin keyWidth) : Fin (selectionWidth pubWidth length keyWidth) :=
  (bit.castAdd (pubWidth+length)).castAdd (length*keyWidth)

def freshWire (i : Fin length) (bit : Fin keyWidth) :
    Fin (selectionWidth pubWidth length keyWidth) :=
  (finProdFinEquiv (i,bit)).natAdd (workWidth pubWidth length keyWidth)

/-- Eight actual NAND gates per selected key bit; all other coordinates are wires. -/
def selectedBit (j i : Fin length) (bit : Fin keyWidth) :
    NandArithmetic.Circuit (selectionWidth pubWidth length keyWidth) 1 :=
  if i = j then NandArithmetic.Circuit.mux.relabel (fun k =>
    if k = 0 then (witnessWire pubWidth length keyWidth j).castAdd (length*keyWidth)
    else if k = 1 then challengeWire pubWidth length keyWidth bit
    else freshWire pubWidth length keyWidth i bit)
  else NandArithmetic.Circuit.select (fun _ => freshWire pubWidth length keyWidth i bit)

def selectedKeys (j : Fin length) :
    NandArithmetic.Circuit (selectionWidth pubWidth length keyWidth) (length*keyWidth) :=
  NandArithmetic.Circuit.bundle (fun k =>
    selectedBit pubWidth length keyWidth j (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

/-- Only public fields and the selected key array cross this output boundary. -/
def selection (j : Fin length) :
    NandArithmetic.Circuit (selectionWidth pubWidth length keyWidth) (pubWidth+length*keyWidth) :=
  (NandArithmetic.Circuit.select (fun i : Fin pubWidth =>
    ((i.castAdd length).natAdd keyWidth).castAdd (length*keyWidth))).fanout
      (selectedKeys pubWidth length keyWidth j)

/-- This is a semantic description of the actual NAND selector, not an oracle. -/
def insertChallenge (j : Fin length) (witness : Bits length)
    (challenge : Bits keyWidth) (keys : Fin length → Bits keyWidth) : Fin length → Bits keyWidth :=
  if witness j then Function.update keys j challenge else keys

set_option backward.isDefEq.respectTransparency false in
theorem selectedBit_eval (j i : Fin length) (bit : Fin keyWidth)
    (challenge : Bits keyWidth) (c : Bits pubWidth × Bits length) (keys : Fin length → Bits keyWidth) :
    (selectedBit pubWidth length keyWidth j i bit).eval
      (Fin.append (workInput pubWidth length keyWidth challenge c) (Circuit.flattenBundle keys)) 0 =
      insertChallenge length keyWidth j c.2 challenge keys i bit := by
  by_cases h : i = j
  · subst i
    simp [selectedBit,insertChallenge,challengeWire,freshWire,witnessWire,workInput,encodeContext,
      Function.comp_def]
    cases c.2 j <;> simp
  · simp [selectedBit,h,insertChallenge,freshWire]
    cases c.2 j <;> simp [Function.update_of_ne h]

set_option backward.isDefEq.respectTransparency false in
theorem selection_eval (j : Fin length) (challenge : Bits keyWidth)
    (c : Bits pubWidth × Bits length) (keys : Fin length → Bits keyWidth) :
    (selection pubWidth length keyWidth j).eval
      (Fin.append (workInput pubWidth length keyWidth challenge c) (Circuit.flattenBundle keys)) =
      encodePublic (c.1, insertChallenge length keyWidth j c.2 challenge keys) := by
  rw [selection,NandArithmetic.Circuit.eval_fanout]
  unfold encodePublic
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp [NandArithmetic.Circuit.eval_select,workInput,encodeContext,Function.comp_def]
  · simp only [Fin.append_right,selectedKeys,NandArithmetic.Circuit.eval_bundle]
    rw [selectedBit_eval]
    rfl

variable {ctxSig testSig : Signature}

/-- Execute the actual context once, and keep only its public prefix and witness. -/
def withContext (C : Circuit ctxSig 0 (pubWidth+length)) :
    Circuit (sumSignature ctxSig (receiverSignature keyWidth)) keyWidth
      (workWidth pubWidth length keyWidth) :=
  ((C.inl (receiverSignature keyWidth)).relabel Fin.elim0).keepInput

/-- Actual context, fresh first-message calls, and real NAND challenge selection. -/
def generate (C : Circuit ctxSig 0 (pubWidth+length)) (j : Fin length) :
    Circuit (sumSignature ctxSig (receiverSignature keyWidth)) keyWidth (pubWidth+length*keyWidth) :=
  ((withContext pubWidth length keyWidth C).comp
    ((freshKeys pubWidth length keyWidth j).inr ctxSig).keepInput).comp
      (Circuit.ofNand (selection pubWidth length keyWidth j))

/-- The whole induced test includes the actual context circuit and the entire T. -/
def circuit (C : Circuit ctxSig 0 (pubWidth+length)) (j : Fin length)
    (T : Circuit testSig (pubWidth+length*keyWidth) 1) :
    Circuit (sumSignature (sumSignature ctxSig (receiverSignature keyWidth)) testSig) keyWidth 1 :=
  ((generate pubWidth length keyWidth C j).inl testSig).comp
    (T.inr (sumSignature ctxSig (receiverSignature keyWidth)))

end NuSeal.EncodedReceiverChallenge
