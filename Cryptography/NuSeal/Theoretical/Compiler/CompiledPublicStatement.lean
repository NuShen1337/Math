import Theoretical.Compiler.CompiledPublicData
import Theoretical.Primitives.KEStatementEncodingRelation

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Fixed public raw statement interface for the scalar compiler

The graph fixes the raw parser layout, padded statement capacity, witness and
random tape lengths before the descriptor is sampled. Index casts preserve
every actual statement and witness bit. The raw verifier is exactly the typed
scalar verifier on every answer, including non-honest Boolean witnesses.
-/
set_option maxHeartbeats 2000000
namespace NuSeal.CompiledPublicStatement
open Compiler KEWitnessEncoding KEStatementEncoding

variable {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat)

noncomputable def fixedLayout : Layout := generatedLayout g (fun _ => false) N
noncomputable def fixedKappa : Nat := generatedKappa g (fun _ => false) N repeatedPayload

/-- All parser dimensions and arithmetic parameters are descriptor-independent. -/
theorem layout_eq (code : CompiledPublicData.Code s) :
    generatedLayout g code N = fixedLayout g N := by
  unfold fixedLayout generatedLayout
  rw [g.parameters_code_independent code (fun _ => false) N]

/-- The padded statement capacity is fixed before any descriptor is generated. -/
theorem kappa_eq (code : CompiledPublicData.Code s) :
    generatedKappa g code N repeatedPayload = fixedKappa g N repeatedPayload := by
  unfold fixedKappa generatedKappa
  rw [layout_eq g N code]
  rfl

/-- The existing fixed witness slots are precisely the fixed parser's slots. -/
theorem witnessLength_eq :
    witnessLength (fixedLayout g N).coefficients (fixedLayout g N).radius =
      CompiledPublicData.length g N := rfl

/-- Cast natural-number capacities without changing any statement bit. -/
theorem valid_cast {p p' : Layout} (hp : p = p') {k k' : Nat} (hk : k = k')
    (bits : StatementBits k) :
    valid p' (fun i => bits (Fin.cast hk.symm i)) = valid p bits := by
  subst p'
  subst k'
  rfl

/-- All transports are only index casts; no decoded witness is substituted. -/
theorem rawR_KE_cast {p p' : Layout} (hp : p = p') {k k' : Nat} (hk : k = k')
    (bits : StatementBits k) (w : KEWitnessEncoding.Witness p'.coefficients p'.radius) :
    rawR_KE p' (fun i => bits (Fin.cast hk.symm i)) w =
      rawR_KE p bits (fun i => w (Fin.cast
        (congrArg (fun l : Layout => witnessLength l.coefficients l.radius) hp) i)) := by
  subst p'
  subst k'
  rfl

/-- The canonical full raw statement generated from the actual uniform tape. -/
noncomputable def statement (code : CompiledPublicData.Code s)
    (tape : CompiledPublicData.Tape g N) : Fin (fixedKappa g N repeatedPayload) → Bool :=
  fun i => encodedGeneratedStatement g code N repeatedPayload (List.ofFn tape)
    (Fin.cast (kappa_eq g N repeatedPayload code).symm i)

/-- The actual parser and raw relation at one fixed public layout and capacity. -/
noncomputable def rawVerify (code : CompiledPublicData.Code s)
    (tape : CompiledPublicData.Tape g N) (w : CompiledPublicData.Witness g N) : Bool :=
  rawR_KE (fixedLayout g N) (statement g N repeatedPayload code tape) w

/-- Canonical residues, every header, capacity and zero padding all check. -/
theorem statement_valid (code : CompiledPublicData.Code s)
    (tape : CompiledPublicData.Tape g N) :
    valid (fixedLayout g N) (statement g N repeatedPayload code tape) = true := by
  unfold statement
  rw [valid_cast (layout_eq g N code) (kappa_eq g N repeatedPayload code)]
  exact encodedGeneratedStatement_valid g code N repeatedPayload (List.ofFn tape)

/-- Equality on every Boolean witness, without a validity or honesty premise. -/
theorem rawVerify_eq (code : CompiledPublicData.Code s)
    (tape : CompiledPublicData.Tape g N) (w : CompiledPublicData.Witness g N) :
    rawVerify g N repeatedPayload code tape w = CompiledPublicData.verify g N code tape w := by
  unfold rawVerify statement
  rw [rawR_KE_cast (layout_eq g N code) (kappa_eq g N repeatedPayload code)]
  exact encodedGeneratedStatement_R_KE g code N repeatedPayload (List.ofFn tape)
    (CompiledPublicData.toGenerated g N code w)

/-- Every answer accepted by the fixed raw interface yields the actual Ext. -/
theorem every_answer_Ext (code : CompiledPublicData.Code s)
    (tape : CompiledPublicData.Tape g N) (w : CompiledPublicData.Witness g N)
    (hw : rawVerify g N repeatedPayload code tape w = true) :
    g.eval code (CompiledPublicData.extract g N code tape w) = true := by
  rw [rawVerify_eq] at hw
  exact CompiledPublicData.every_answer g N code tape w hw

/-- Honest Fwd is accepted on every tape, without conditioning or rejection. -/
theorem Fwd_valid (point : Fin a → Bool) (code : CompiledPublicData.Code s)
    (tape : CompiledPublicData.Tape g N) (hp : g.eval code point = true) :
    rawVerify g N repeatedPayload code tape
      (CompiledPublicData.witness g N point code tape) = true := by
  rw [rawVerify_eq]
  exact CompiledPublicData.witness_valid g N point code tape hp

/-- The complete fixed-interface encode/Ext path recovers the entire point. -/
theorem Ext_Fwd (point : Fin a → Bool) (code : CompiledPublicData.Code s)
    (tape : CompiledPublicData.Tape g N) (hp : g.eval code point = true) :
    CompiledPublicData.extract g N code tape
      (CompiledPublicData.witness g N point code tape) = point :=
  CompiledPublicData.extract_witness g N point code tape hp

end NuSeal.CompiledPublicStatement

#print axioms NuSeal.CompiledPublicStatement.rawVerify_eq
#print axioms NuSeal.CompiledPublicStatement.every_answer_Ext
#print axioms NuSeal.CompiledPublicStatement.Fwd_valid
