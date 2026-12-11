import Theoretical.Transfer.PublicSourceReduction
import Theoretical.Primitives.KEWitnessEncoding

/-! # Concrete shared-descriptor compiler data for honest generation

One common evaluator fixes all public dimensions, witness length and random
tape length before the actual obfuscated descriptor is known. Public data is
sampled without a planted point; Fwd alone receives that point. Every accepted
outer-OT witness is decoded by the actual scalar Ext.
-/
set_option maxHeartbeats 2000000

namespace NuSeal.CompiledPublicData
open Compiler KEWitnessEncoding FiniteRealLaw

variable {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)

noncomputable def parameters := (g.pinned (fun _ => false)).compilerParameters N
noncomputable def length := generatedWitnessLength g (fun _ => false) N
noncomputable def tapeLength := (g.pinned (fun _ => false)).rawTapeLength N
abbrev Code (s : Nat) := Fin s → Bool
abbrev Tape := Fin (tapeLength g N) → Bool
abbrev Witness := Fin (length g N) → Bool

theorem parameters_eq (code : Code s) : (g.pinned code).compilerParameters N = parameters g N :=
  g.parameters_code_independent code (fun _ => false) N

theorem length_eq (code : Code s) : generatedWitnessLength g code N = length g N := by
  unfold length generatedWitnessLength
  rw [parameters_eq g N code]
  rfl

theorem tapeLength_eq (code : Code s) : (g.pinned code).rawTapeLength N = tapeLength g N := by
  unfold tapeLength PinnedProgram.rawTapeLength PinnedProgram.wordWidth PinnedProgram.tagWidth
  rw [g.parameters_code_independent code (fun _ => false) N]

/-- A deterministic index cast only; this does not alter any witness bit. -/
noncomputable def toGenerated (code : Code s) (w : Witness g N) : GeneratedWitness g code N :=
  fun i => w (Fin.cast (length_eq g N code) i)

noncomputable def fromGenerated (code : Code s) (w : GeneratedWitness g code N) : Witness g N :=
  fun i => w (Fin.cast (length_eq g N code).symm i)

private theorem castFun_cancel {u v : Nat} (h : u = v) (w : Fin u → Bool) :
    (fun i => w (Fin.cast h.symm (Fin.cast h i))) = w := by
  cases h
  rfl

@[simp] theorem to_from (code : Code s) (w : GeneratedWitness g code N) :
    toGenerated g N code (fromGenerated g N code w) = w :=
  castFun_cancel (length_eq g N code) w

@[simp] theorem from_to (code : Code s) (w : Witness g N) :
    fromGenerated g N code (toGenerated g N code w) = w :=
  castFun_cancel (length_eq g N code).symm w

/-- All prescribed public compiler tape bits are sampled, with no rejection. -/
noncomputable def publicData (_ : Code s) : FiniteRealLaw (Tape g N) := uniform _

noncomputable def verify (code : Code s) (tape : Tape g N) (w : Witness g N) : Bool :=
  generatedR_KE g code N (List.ofFn tape) (toGenerated g N code w)

noncomputable def extract (code : Code s) (tape : Tape g N) (w : Witness g N) : Fin a → Bool :=
  g.ScalarExt code N (List.ofFn tape) (generatedDecode g code N (toGenerated g N code w))

/-- Actual all-answer scalar compiler theorem, after only fixed-length casts. -/
theorem every_answer (code : Code s) (tape : Tape g N) (w : Witness g N)
    (hw : verify g N code tape w = true) : g.eval code (extract g N code tape w) = true :=
  generatedR_KE_every_answer_Ext g code N (List.ofFn tape) (toGenerated g N code w) hw

noncomputable def witness (point : Fin a → Bool) (code : Code s) (tape : Tape g N) : Witness g N :=
  fromGenerated g N code (encodedScalarFwd g code N (List.ofFn tape) point)

/-- Honest Fwd is valid for every tape on any accepted point. -/
theorem witness_valid (point : Fin a → Bool) (code : Code s) (tape : Tape g N)
    (hp : g.eval code point = true) : verify g N code tape (witness g N point code tape) = true := by
  unfold verify witness
  rw [to_from]
  exact encodedScalarFwd_valid g code N (List.ofFn tape) point hp

/-- The actual integers and all secret bits survive the complete encode/Ext path. -/
theorem extract_witness (point : Fin a → Bool) (code : Code s) (tape : Tape g N)
    (hp : g.eval code point = true) : extract g N code tape (witness g N point code tape) = point := by
  unfold extract witness
  rw [to_from]
  exact encodedScalarFwd_Ext g code N (List.ofFn tape) point hp

/-- The fixed tape has exactly the original parser's prescribed length. -/
theorem tape_list_length (code : Code s) (tape : Tape g N) :
    (List.ofFn tape).length = (g.pinned code).rawTapeLength N := by
  rw [List.length_ofFn, tapeLength_eq]

end NuSeal.CompiledPublicData
