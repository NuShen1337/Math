import Theoretical.Encryption.Encoded.EncodedOriginalPayloadCodec

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # A fixed NAND circuit for repeated original M encryption
Each repetition appends the original raw-encryption DAG once. All output bits
within a repetition therefore consume the same complete original random tape.
The graph depends only on Config and repetition count, never on a sampled key.
-/
noncomputable section
namespace NuSeal.EncodedOriginalPayload
open InnerMatrixScheme InnerMatrixEncryptionCircuit NandArithmetic FiniteRealLaw
open scoped BigOperators

/-- Flatten complete blocks in the same order as original repeatEncrypt. -/
def flattenBlocks {R w : Nat} (ys : Fin R → Bits w) : Bits (R*w) :=
  fun i => ys (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def blockJoinIndex {R w : Nat} : Fin ((R+1)*w) → Fin (w+R*w) :=
  fun i => let p := finProdFinEquiv.symm i
    Fin.cases (p.2.castAdd (R*w))
      (fun r => (finProdFinEquiv (r,p.2)).natAdd w) p.1

theorem append_flattenBlocks {R w : Nat} (head : Bits w) (tail : Fin R → Bits w) :
    Fin.append head (flattenBlocks tail) ∘ blockJoinIndex =
      flattenBlocks (Fin.cons head tail) := by
  funext i
  obtain ⟨⟨r,j⟩, rfl⟩ := finProdFinEquiv.surjective i
  induction r using Fin.cases with
  | zero => simp [blockJoinIndex, flattenBlocks]
  | succ r => simp [blockJoinIndex, flattenBlocks]

/-- Unroll each full multi-output NAND circuit exactly once. -/
def blockBundle {n w : Nat} : {R : Nat} → (Fin R → Circuit n w) → Circuit n (R*w)
  | 0, _ => Circuit.select (fun i => Fin.elim0 (Fin.cast (Nat.zero_mul w) i))
  | R+1, cs => ((cs 0).fanout (blockBundle (fun i : Fin R => cs i.succ))).mapOutput blockJoinIndex

@[simp] theorem blockBundle_eval {n w R : Nat} (cs : Fin R → Circuit n w) (x : Bits n) :
    (blockBundle cs).eval x = flattenBlocks (fun r => (cs r).eval x) := by
  induction R with
  | zero => funext i; exact Fin.elim0 (Fin.cast (Nat.zero_mul w) i)
  | succ R ih =>
    simp only [blockBundle, Circuit.eval_mapOutput, Circuit.eval_fanout, ih]
    rw [append_flattenBlocks]
    funext i
    obtain ⟨⟨r,j⟩, rfl⟩ := finProdFinEquiv.surjective i
    induction r using Fin.cases <;> simp [flattenBlocks]

@[simp] theorem blockBundle_gates {n w R : Nat} (cs : Fin R → Circuit n w) :
    (blockBundle cs).gates = ∑ r, (cs r).gates := by
  induction R with
  | zero => simp [blockBundle]
  | succ R ih => simp only [blockBundle, Circuit.gates_mapOutput, Circuit.gates_fanout,
      ih, Fin.sum_univ_succ]

def inputWidth (c : Config) (R : Nat) := publicWidth c + (1+repeatedTapeWidth c R)

def encodeInput (c : Config) (R : Nat) (pk : PublicKey c) (b : Bool)
    (tape : Bits (repeatedTapeWidth c R)) : Bits (inputWidth c R) :=
  Fin.append (encodePublic c pk) (Fin.append (fun _ : Fin 1 => b) tape)

/-- Public key coordinates, one message bit, and the selected complete raw tape. -/
def repetitionInputIndex (c : Config) (R : Nat) (r : Fin R) :
    Fin (rawLength c) → Fin (inputWidth c R) :=
  (Sum.elim (fun p => (publicIndex c p).castAdd (1+repeatedTapeWidth c R))
    (Sum.elim (fun _ => ((0 : Fin 1).castAdd (repeatedTapeWidth c R)).natAdd (publicWidth c))
      (Sum.elim
        (fun p => ((finProdFinEquiv (r,tapeIndex c (.inl p))).natAdd 1).natAdd (publicWidth c))
        (fun p => ((finProdFinEquiv (r,tapeIndex c (.inr p))).natAdd 1).natAdd (publicWidth c)))))
    ∘ (Fintype.equivFin (RawPosition c)).symm

/-- The physical selector reconstructs the complete original input, without
conditioning or replacing either finite sampler. -/
theorem repetitionInputIndex_encode (c : Config) (R : Nat) (r : Fin R)
    (pk : PublicKey c) (b : Bool) (tapes : RepeatedTape c R) :
    encodeInput c R pk b (encodeRepeatedTape c R tapes) ∘ repetitionInputIndex c R r =
      rawInput c pk b (tapes r) := by
  funext i
  obtain ⟨p, rfl⟩ := (Fintype.equivFin (RawPosition c)).surjective i
  rcases p with ⟨f,j⟩ | (_ | (⟨f,j⟩ | ⟨f,j⟩))
  all_goals simp [repetitionInputIndex, encodeInput, encodeRepeatedTape, rawInput,
    publicIndex, encodePublic, tapeIndex, encodeTape, Function.comp_def]

/-- A single fixed dimension-only graph. The key and message are ordinary inputs. -/
def repeatedCircuit (c : Config) (R : Nat) : Circuit (inputWidth c R) (R*c.payloadLength) :=
  blockBundle (fun r => (rawEncryptionCircuit c).relabel (repetitionInputIndex c R r))

/-- Exact pointwise output of all original finite algorithms. -/
theorem repeatedCircuit_original (c : Config) (hc : c.Fits) (R : Nat)
    (pk : PublicKey c) (b : Bool) (tapes : RepeatedTape c R) :
    (repeatedCircuit c R).eval (encodeInput c R pk b (encodeRepeatedTape c R tapes)) =
      repeatEncrypt c R pk b tapes := by
  simp only [repeatedCircuit, blockBundle_eval, Circuit.eval_relabel,
    repetitionInputIndex_encode, rawEncryptionCircuit_original c hc]
  rfl

/-- Every flat fair-bit tape is interpreted, not only encoded sample tapes. -/
theorem repeatedCircuit_eval (c : Config) (hc : c.Fits) (R : Nat)
    (pk : PublicKey c) (b : Bool) (tape : Bits (repeatedTapeWidth c R)) :
    (repeatedCircuit c R).eval (encodeInput c R pk b tape) =
      repeatEncrypt c R pk b (decodeRepeatedTape c R tape) := by
  simpa only [encodeRepeatedTape_decodeRepeatedTape] using
    repeatedCircuit_original c hc R pk b (decodeRepeatedTape c R tape)

/-- The actual NAND output has exactly the original repeated payload law. -/
theorem repeatedCircuit_law (c : Config) (hc : c.Fits) (R : Nat)
    (pk : PublicKey c) (b : Bool) :
    (uniform (Bits (repeatedTapeWidth c R))).map
      (fun tape => (repeatedCircuit c R).eval (encodeInput c R pk b tape)) =
      repeatedPayloadLaw c R pk b := by
  simp only [repeatedCircuit_eval c hc]
  have h := congrArg (fun law => law.map (repeatEncrypt c R pk b)) (repeatedTape_uniform c R)
  simpa only [map_map, repeatedPayloadLaw, Function.comp_def] using h

/-- No output-bit replication: one original multi-output DAG per repetition. -/
@[simp] theorem repeatedCircuit_gates (c : Config) (R : Nat) :
    (repeatedCircuit c R).gates = R * (rawEncryptionCircuit c).gates := by
  simp [repeatedCircuit]

end NuSeal.EncodedOriginalPayload
