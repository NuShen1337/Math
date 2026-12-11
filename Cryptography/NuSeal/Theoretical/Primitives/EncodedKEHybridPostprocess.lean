import Theoretical.Primitives.EncodedKEHybridLiteral
import Theoretical.Primitives.EncodedKEEncryptionCodec
import Theoretical.Primitives.EncodedKEEncryptionPrimitives

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! The selected-view KE postprocessor has physical sender calls and literal
keys/selector advice. Labels and the online gcIO result remain runtime wires. -/
namespace NuSeal.EncodedKEHybrid
open EncodedOracleDAG FiniteRealLaw EncodedKEEncryption

def viewWidth (Lw known r codeWidth : Nat) := codeWidth+(Lw+known)*(1+r)
def encodeView {Lw known r codeWidth : Nat}
    (view : Garbling.View (Lw+known) (Bits r) (Bits codeWidth)) :
    Bits (viewWidth Lw known r codeWidth) :=
  Fin.append view.1 (encodeKnownLabels view.2)

def postAdviceWidth (Lw keyWidth : Nat) := Lw*keyWidth+(Lw+2)
def postAdvice {Lw keyWidth : Nat} (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw) :
    Bits (postAdviceWidth Lw keyWidth) :=
  Fin.append (fun p => keys (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
    (Fin.append selector (fun b : Fin 2 => b.val == 1))
def postStateWidth (Lw known r keyWidth codeWidth : Nat) :=
  postAdviceWidth Lw keyWidth+viewWidth Lw known r codeWidth
def postConstant {Lw known r keyWidth codeWidth : Nat} (b : Bool) :
    Fin (postStateWidth Lw known r keyWidth codeWidth) :=
  (((if b then (1 : Fin 2) else 0).natAdd Lw).natAdd (Lw*keyWidth)).castAdd _
def postViewWire {Lw known r keyWidth codeWidth : Nat}
    (i : Fin (viewWidth Lw known r codeWidth)) : Fin (postStateWidth Lw known r keyWidth codeWidth) :=
  i.natAdd (postAdviceWidth Lw keyWidth)
def postLabelWire {Lw known r keyWidth codeWidth : Nat} (i : Fin (Lw+known))
    (bit : Fin (1+r)) : Fin (postStateWidth Lw known r keyWidth codeWidth) :=
  postViewWire ((finProdFinEquiv (i,bit)).natAdd codeWidth)
def postSenderWire {Lw known r keyWidth codeWidth : Nat} (selector : Bits Lw)
    (i : KE.Calls Lw r) : Fin (keyWidth+2) → Fin (postStateWidth Lw known r keyWidth codeWidth) :=
  Fin.append
    (fun b => ((finProdFinEquiv ((KE.callCoordinates i).1,b)).castAdd (Lw+2)).castAdd _)
    (fun b => if (b.val == 1) = selector (KE.callCoordinates i).1
      then postLabelWire ((KE.callCoordinates i).1.castAdd known) (KE.callCoordinates i).2
      else postConstant false)
def postState {Lw known r keyWidth codeWidth : Nat} (keys : Fin Lw → Bits keyWidth)
    (selector : Bits Lw) (view : Garbling.View (Lw+known) (Bits r) (Bits codeWidth)) :
    Bits (postStateWidth Lw known r keyWidth codeWidth) := Fin.append (postAdvice keys selector) (encodeView view)

@[simp] theorem postState_constant {Lw known r keyWidth codeWidth : Nat}
    (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw)
    (view : Garbling.View (Lw+known) (Bits r) (Bits codeWidth)) (b : Bool) :
    postState keys selector view (postConstant b) = b := by
  cases b <;> simp [postState,postAdvice,postConstant]
@[simp] theorem postState_view {Lw known r keyWidth codeWidth : Nat}
    (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw)
    (view : Garbling.View (Lw+known) (Bits r) (Bits codeWidth)) (i : Fin (viewWidth Lw known r codeWidth)) :
    postState keys selector view (postViewWire i) = encodeView view i := by
  simp [postState,postViewWire]
@[simp] theorem postState_label {Lw known r keyWidth codeWidth : Nat}
    (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw)
    (view : Garbling.View (Lw+known) (Bits r) (Bits codeWidth))
    (i : Fin (Lw+known)) (b : Fin (1+r)) :
    postState keys selector view (postLabelWire i b) = KE.encodeLabel (view.2 i) b := by
  simp [postLabelWire,encodeView,encodeKnownLabels]

theorem postState_sender {Lw known r keyWidth codeWidth : Nat}
    (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw)
    (view : Garbling.View (Lw+known) (Bits r) (Bits codeWidth)) (i : KE.Calls Lw r) :
    postState keys selector view ∘ postSenderWire selector i =
      senderInput (keys (KE.callCoordinates i).1)
        (KE.selectedPayload (selector (KE.callCoordinates i).1)
          (view.2 ((KE.callCoordinates i).1.castAdd known)) (KE.callCoordinates i).2) := by
  funext j
  refine Fin.addCases (fun b => ?_) (fun b => ?_) j
  · simp only [postState,postAdvice,postSenderWire,senderInput,Function.comp_apply,
      Fin.append_left,Equiv.symm_apply_apply]
  · simp only [Function.comp_apply,postSenderWire,Fin.append_right,senderInput,KE.selectedPayload]
    split <;> simp_all

def postFinishWire {Lw known r keyWidth codeWidth responseWidth : Nat} :
    Fin (ciphertextLength Lw known r codeWidth responseWidth) →
      Fin (postStateWidth Lw known r keyWidth codeWidth+(Lw*KE.labelBits r)*responseWidth) :=
  Fin.append (fun i : Fin codeWidth => (postViewWire (i.castAdd ((Lw+known)*(1+r)))).castAdd _)
    (Fin.append (fun p : Fin (known*(1+r)) =>
      (postLabelWire ((finProdFinEquiv.symm p).1.natAdd Lw) (finProdFinEquiv.symm p).2).castAdd _)
      (fun p => p.natAdd (postStateWidth Lw known r keyWidth codeWidth)))

def postprocessCircuit {Lw known r keyWidth codeWidth responseWidth : Nat}
    (freshWidth descriptorWidth : Nat) (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw) :
    Circuit (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth)
      (viewWidth Lw known r codeWidth) (ciphertextLength Lw known r codeWidth responseWidth) :=
  ((advice (viewWidth Lw known r codeWidth) (postAdvice keys selector)).fanout (Circuit.select id)).comp
    ((EncodedKEEncryptionBatch.batchWithInput
      (σ := signature freshWidth descriptorWidth keyWidth codeWidth responseWidth) .sender (postSenderWire selector) (postConstant true)).mapOutput
      postFinishWire)

theorem postFinish_exact {Lw known r keyWidth codeWidth responseWidth : Nat}
    (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw)
    (view : Garbling.View (Lw+known) (Bits r) (Bits codeWidth))
    (responses : KE.Calls Lw r → Bits responseWidth) :
    Fin.append (postState keys selector view) (EncodedKEEncryptionBatch.flattenResponses responses) ∘
      postFinishWire = encodeCiphertext ((view.1, fun i => view.2 (i.natAdd Lw)),responses) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [postFinishWire,encodeCiphertext,encodeView]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [postFinishWire,encodeCiphertext,encodeKnownLabels]
    · simp [postFinishWire,encodeCiphertext,
        EncodedKEEncryptionBatch.flattenResponses,Circuit.flattenBundle]

theorem postprocessCircuit_exact {Lw known r keyWidth codeWidth responseWidth : Nat}
    (freshWidth descriptorWidth : Nat) {RT ST : Type*} [Fintype ST] [Nonempty ST]
    (outer : TwoMessageOT RT ST (Bits keyWidth) (Bits responseWidth))
    (gcIO : Bits descriptorWidth → FiniteRealLaw (Bits codeWidth))
    (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw)
    (view : Garbling.View (Lw+known) (Bits r) (Bits codeWidth)) :
    (postprocessCircuit freshWidth descriptorWidth keys selector).eval (primitiveSemantics outer gcIO)
      (encodeView view) = (KE.postprocess outer keys selector view).map encodeCiphertext := by
  simp only [postprocessCircuit,Circuit.eval_comp,Circuit.eval_fanout,advice_eval,
    Circuit.eval_select,law_map_pure,FiniteRealLaw.pure_bind,FiniteRealLaw.pure_bind,
    Circuit.eval_mapOutput,EncodedKEEncryptionBatch.batchWithInput_eval]
  change ((independent (fun i : KE.Calls Lw r => slotLaw (primitiveSemantics outer gcIO) .sender
    (postState keys selector view ∘ postSenderWire selector i)
    (postState keys selector view (postConstant true)))).map _).map _ = _
  simp only [postState_sender,postState_constant,slotLaw,↓reduceIte,primitiveSemantics_senderInput]
  have h := independent_map (fun _ : KE.Calls Lw r => uniform ST)
    (fun i => outer.send (keys (KE.callCoordinates i).1)
      (KE.selectedPayload (selector (KE.callCoordinates i).1)
        (view.2 ((KE.callCoordinates i).1.castAdd known)) (KE.callCoordinates i).2))
  simp only [TwoMessageOT.senderLaw]
  rw [← h]
  apply eq_of_expect_eq
  intro test
  simp only [expect_map,KE.postprocess,Function.comp_id]
  apply expect_congr
  intro tapes
  exact congrArg test (postFinish_exact keys selector view _)

@[simp] theorem postprocessCircuit_constants {Lw known r keyWidth codeWidth responseWidth : Nat}
    (freshWidth descriptorWidth : Nat) (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw) :
    (postprocessCircuit (known := known) (r := r) (codeWidth := codeWidth)
      (responseWidth := responseWidth) freshWidth descriptorWidth keys selector).program.constants =
        postAdviceWidth Lw keyWidth := by
  simp [postprocessCircuit,Circuit.mapOutput,Circuit.select,Program.constants]
@[simp] theorem postprocessCircuit_gates {Lw known r keyWidth codeWidth responseWidth : Nat}
    (freshWidth descriptorWidth : Nat) (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw) :
    (postprocessCircuit (known := known) (r := r) (codeWidth := codeWidth)
      (responseWidth := responseWidth) freshWidth descriptorWidth keys selector).program.gates = 0 := by
  simp [postprocessCircuit,Circuit.mapOutput,Circuit.select,Program.gates]
@[simp] theorem postprocessCircuit_calls {Lw known r keyWidth codeWidth responseWidth : Nat}
    (freshWidth descriptorWidth : Nat) (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw) :
    (postprocessCircuit (known := known) (r := r) (codeWidth := codeWidth)
      (responseWidth := responseWidth) freshWidth descriptorWidth keys selector).program.calls =
        Lw*KE.labelBits r := by
  simp [postprocessCircuit,Circuit.mapOutput,Circuit.select,Program.calls]
@[simp] theorem postprocessCircuit_oracleCost {Lw known r keyWidth codeWidth responseWidth : Nat}
    (freshWidth descriptorWidth : Nat) (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw)
    (price : Primitive → Nat) :
    (postprocessCircuit (known := known) (r := r) (codeWidth := codeWidth)
      (responseWidth := responseWidth) freshWidth descriptorWidth keys selector).program.oracleCost price =
        (Lw*KE.labelBits r)*price .sender := by
  simp [postprocessCircuit,Circuit.mapOutput,Circuit.select,Program.oracleCost]

end NuSeal.EncodedKEHybrid
