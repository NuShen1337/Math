import Theoretical.Primitives.EncodedKEEncryptionLabels
import Theoretical.Circuits.EncodedOracleDAGWiring

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Fixed bit-width primitive boundaries; there is no encryption operation. -/
namespace NuSeal.EncodedKEEncryption
open FiniteRealLaw
inductive Primitive where
  | fairBits | gcIO | sender
  deriving DecidableEq, Fintype
def signature (freshWidth descriptorWidth keyWidth codeWidth responseWidth : Nat) : EncodedOracleDAG.Signature where
  Op := Primitive
  finite := inferInstance
  inputArity | .fairBits => 0 | .gcIO => descriptorWidth | .sender => keyWidth+2
  outputArity | .fairBits => freshWidth | .gcIO => codeWidth | .sender => responseWidth
noncomputable def primitiveSemantics {freshWidth descriptorWidth keyWidth codeWidth responseWidth : Nat}
    {RT ST : Type*} [Fintype ST] [Nonempty ST]
    (outer : TwoMessageOT RT ST (EncodedOracleDAG.Bits keyWidth) (EncodedOracleDAG.Bits responseWidth))
    (gcIO : EncodedOracleDAG.Bits descriptorWidth → FiniteRealLaw (EncodedOracleDAG.Bits codeWidth)) :
    EncodedOracleDAG.Semantics (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth)
  | .fairBits, _ => uniform (EncodedOracleDAG.Bits freshWidth)
  | .gcIO, descriptor => gcIO descriptor
  | .sender, args => outer.senderLaw (fun j => args (j.castAdd 2))
      (fun b => args ((if b then (1 : Fin 2) else 0).natAdd keyWidth))
@[simp] theorem primitiveSemantics_senderInput
    {freshWidth descriptorWidth keyWidth codeWidth responseWidth : Nat}
    {RT ST : Type*} [Fintype ST] [Nonempty ST]
    (outer : TwoMessageOT RT ST (EncodedOracleDAG.Bits keyWidth) (EncodedOracleDAG.Bits responseWidth))
    (gcIO : EncodedOracleDAG.Bits descriptorWidth → FiniteRealLaw (EncodedOracleDAG.Bits codeWidth))
    (key : EncodedOracleDAG.Bits keyWidth) (payload : Bool → Bool) :
    primitiveSemantics (freshWidth := freshWidth) outer gcIO .sender (senderInput key payload) =
      outer.senderLaw key payload := by
  change outer.senderLaw (fun j => senderInput key payload (j.castAdd 2))
    (fun b => senderInput key payload ((if b then (1 : Fin 2) else 0).natAdd keyWidth)) = _
  congr 1
  · funext j; simp [senderInput]
  · funext b; cases b <;> simp [senderInput]
def callRetain {σ : EncodedOracleDAG.Signature} {n : Nat} (op : σ.Op)
    (bundle : Fin (σ.inputArity op) → Fin n) (enable : Fin n) :
    EncodedOracleDAG.Circuit σ n (n+σ.outputArity op) :=
  ⟨n+σ.outputArity op, .oracle (.inputs n) op bundle enable, id⟩
theorem callRetain_eval {σ : EncodedOracleDAG.Signature} {n : Nat} (sem : EncodedOracleDAG.Semantics σ)
    (op : σ.Op) (bundle : Fin (σ.inputArity op) → Fin n) (enable : Fin n) (x : EncodedOracleDAG.Bits n) :
    (callRetain op bundle enable).eval sem x =
      (EncodedOracleDAG.slotLaw sem op (x ∘ bundle) (x enable)).map (Fin.append x) := by
  apply eq_of_expect_eq
  intro test
  simp only [callRetain, EncodedOracleDAG.Circuit.eval, EncodedOracleDAG.eval_oracle_slotLaw,
    EncodedOracleDAG.Program.eval, expect_map, expect_bind, expect_pure]
  rfl
@[simp] theorem callRetain_oracleCost {σ : EncodedOracleDAG.Signature} {n : Nat} (price : σ.Op → Nat)
    (op : σ.Op) (bundle : Fin (σ.inputArity op) → Fin n) (enable : Fin n) :
    (callRetain op bundle enable).program.oracleCost price = price op := by
  simp [callRetain, EncodedOracleDAG.Program.oracleCost]
@[simp] theorem callRetain_constants {σ : EncodedOracleDAG.Signature} {n : Nat} (op : σ.Op)
    (bundle : Fin (σ.inputArity op) → Fin n) (enable : Fin n) :
    (callRetain op bundle enable).program.constants = 0 := rfl
@[simp] theorem callRetain_gates {σ : EncodedOracleDAG.Signature} {n : Nat} (op : σ.Op)
    (bundle : Fin (σ.inputArity op) → Fin n) (enable : Fin n) :
    (callRetain op bundle enable).program.gates = 0 := rfl
@[simp] theorem callRetain_calls {σ : EncodedOracleDAG.Signature} {n : Nat} (op : σ.Op)
    (bundle : Fin (σ.inputArity op) → Fin n) (enable : Fin n) :
    (callRetain op bundle enable).program.calls = 1 := rfl
@[simp] theorem callRetain_oracleWires {σ : EncodedOracleDAG.Signature} {n : Nat} (op : σ.Op)
    (bundle : Fin (σ.inputArity op) → Fin n) (enable : Fin n) :
    (callRetain op bundle enable).program.oracleWires = σ.outputArity op := by
  simp [callRetain, EncodedOracleDAG.Program.oracleWires]
end NuSeal.EncodedKEEncryption
