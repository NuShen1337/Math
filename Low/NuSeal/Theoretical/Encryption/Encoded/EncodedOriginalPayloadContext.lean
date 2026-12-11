import Theoretical.Encryption.Encoded.EncodedOriginalPayloadCircuit

/-! # Physical public-key selectors inside explicit classical context
The context is an ordinary runtime bit vector, and may include the entire public
statement and the prepared attack description. A fixed selector identifies the
original M public-key bits. There is no public sample or secret in the graph.
-/
noncomputable section
namespace NuSeal.EncodedOriginalPayload
open InnerMatrixScheme NandArithmetic FiniteRealLaw

/-- Retain the literal message and every tape bit; select only the public M key. -/
def contextInputIndex (c : Config) (R contextWidth : Nat)
    (publicSelector : Fin (publicWidth c) → Fin contextWidth) :
    Fin (inputWidth c R) → Fin (contextWidth+(1+repeatedTapeWidth c R)) :=
  Fin.addCases (fun i => (publicSelector i).castAdd (1+repeatedTapeWidth c R))
    (fun i => i.natAdd contextWidth)

/-- Actual NAND payload implementation for an arbitrary fixed context layout. -/
def contextCircuit (c : Config) (R contextWidth : Nat)
    (publicSelector : Fin (publicWidth c) → Fin contextWidth) :
    Circuit (contextWidth+(1+repeatedTapeWidth c R)) (R*c.payloadLength) :=
  (repeatedCircuit c R).relabel (contextInputIndex c R contextWidth publicSelector)

theorem contextInputIndex_encode (c : Config) (R contextWidth : Nat)
    (publicSelector : Fin (publicWidth c) → Fin contextWidth)
    (context : Bits contextWidth) (pk : PublicKey c)
    (hpublic : context ∘ publicSelector = encodePublic c pk)
    (b : Bool) (tape : Bits (repeatedTapeWidth c R)) :
    Fin.append context (Fin.append (fun _ : Fin 1 => b) tape) ∘
      contextInputIndex c R contextWidth publicSelector = encodeInput c R pk b tape := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa [contextInputIndex, encodeInput, Function.comp_def] using congrFun hpublic j
  · simp [contextInputIndex, encodeInput, Function.comp_def]

/-- The only premise is the literal bit-layout identity of the public key. -/
theorem contextCircuit_eval (c : Config) (hc : c.Fits) (R contextWidth : Nat)
    (publicSelector : Fin (publicWidth c) → Fin contextWidth)
    (context : Bits contextWidth) (pk : PublicKey c)
    (hpublic : context ∘ publicSelector = encodePublic c pk)
    (b : Bool) (tape : Bits (repeatedTapeWidth c R)) :
    (contextCircuit c R contextWidth publicSelector).eval
      (Fin.append context (Fin.append (fun _ : Fin 1 => b) tape)) =
      repeatEncrypt c R pk b (decodeRepeatedTape c R tape) := by
  rw [contextCircuit, Circuit.eval_relabel,
    contextInputIndex_encode c R contextWidth publicSelector context pk hpublic,
    repeatedCircuit_eval c hc]

/-- Close the original repeated payload law, without a caller-supplied payload law. -/
theorem contextCircuit_law (c : Config) (hc : c.Fits) (R contextWidth : Nat)
    (publicSelector : Fin (publicWidth c) → Fin contextWidth)
    (context : Bits contextWidth) (pk : PublicKey c)
    (hpublic : context ∘ publicSelector = encodePublic c pk) (b : Bool) :
    (uniform (Bits (repeatedTapeWidth c R))).map
      (fun tape => (contextCircuit c R contextWidth publicSelector).eval
        (Fin.append context (Fin.append (fun _ : Fin 1 => b) tape))) =
      repeatedPayloadLaw c R pk b := by
  have h := repeatedCircuit_law c hc R pk b
  simpa only [contextCircuit_eval c hc R contextWidth publicSelector context pk hpublic,
    repeatedCircuit_eval c hc] using h

@[simp] theorem contextCircuit_gates (c : Config) (R contextWidth : Nat)
    (publicSelector : Fin (publicWidth c) → Fin contextWidth) :
    (contextCircuit c R contextWidth publicSelector).gates =
      R * (InnerMatrixEncryptionCircuit.rawEncryptionCircuit c).gates := by
  simp [contextCircuit]

/-- A common layout: all earlier public fields, the Extra M key, all later fields. -/
def blockPublicSelector (c : Config) (leading trailing : Nat) :
    Fin (publicWidth c) → Fin (leading+(publicWidth c+trailing)) :=
  fun i => (i.castAdd trailing).natAdd leading

@[simp] theorem blockPublicSelector_encode (c : Config) (leading trailing : Nat)
    (before : Bits leading) (pk : PublicKey c) (after : Bits trailing) :
    Fin.append before (Fin.append (encodePublic c pk) after) ∘
      blockPublicSelector c leading trailing = encodePublic c pk := by
  funext i
  simp [blockPublicSelector]

/-- With that concrete runtime layout, no layout premise remains. -/
theorem blockContextCircuit_law (c : Config) (hc : c.Fits) (R leading trailing : Nat)
    (before : Bits leading) (pk : PublicKey c) (after : Bits trailing) (b : Bool) :
    (uniform (Bits (repeatedTapeWidth c R))).map
      (fun tape => (contextCircuit c R (leading+(publicWidth c+trailing))
        (blockPublicSelector c leading trailing)).eval
          (Fin.append (Fin.append before (Fin.append (encodePublic c pk) after))
            (Fin.append (fun _ : Fin 1 => b) tape))) =
      repeatedPayloadLaw c R pk b :=
  contextCircuit_law c hc R _ _ _ pk (blockPublicSelector_encode c leading trailing before pk after) b

end NuSeal.EncodedOriginalPayload
