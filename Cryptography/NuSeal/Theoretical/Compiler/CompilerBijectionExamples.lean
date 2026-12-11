import Theoretical.Compiler.CompilerBijection

/-! # Non-point-function applications and a necessary-budget counterexample

Conjunction has one accepted input, parity has two, and a contradictory pin
has none. The same generic compiler transports these exact counts. The last
example demonstrates that a norm upper bound without exact budget saturation
does not imply canonicality.
-/
namespace NuSeal.CompilerBijectionExamples
open Compiler EveryAnswer

def andProgram : NandProgram 2 4 :=
  .step (.step (.inputs 2) 0 1) 2 2

def andPredicate : PinnedProgram 2 4 := ⟨andProgram, [], 3⟩

def xorProgram : NandProgram 2 6 :=
  .step (.step (.step (.step (.inputs 2) 0 1) 0 2) 1 2) 3 4

def xorPredicate : PinnedProgram 2 6 := ⟨xorProgram, [], 5⟩

def impossiblePredicate : PinnedProgram 2 4 := ⟨andProgram, [(3, false)], 3⟩

instance (p : PinnedProgram n m) : DecidablePred p.Accepts := by
  intro x
  unfold PinnedProgram.Accepts
  infer_instance

theorem and_count : Fintype.card {x // andPredicate.Accepts x} = 1 := by decide
theorem xor_count : Fintype.card {x // xorPredicate.Accepts x} = 2 := by decide
theorem impossible_count : Fintype.card {x // impossiblePredicate.Accepts x} = 0 := by decide

/-- The count result applies to any concrete compiler implementing the exact
interface, in particular `PinnedProgram.exactGeneratedCompiler` for every
public tape. It is independent of a planted point or source instance. -/
theorem and_answer_count {B : Type*} {S : B → Prop}
    (e : ExactCompiler andPredicate.Accepts S) :
    @Fintype.card {z // S z} e.legalFintype = 1 := by
  rw [e.card_legal, and_count]

theorem xor_answer_count {B : Type*} {S : B → Prop}
    (e : ExactCompiler xorPredicate.Accepts S) :
    @Fintype.card {z // S z} e.legalFintype = 2 := by
  rw [e.card_legal, xor_count]

theorem impossible_answer_count {B : Type*} {S : B → Prop}
    (e : ExactCompiler impossiblePredicate.Accepts S) :
    @Fintype.card {z // S z} e.legalFintype = 0 := by
  rw [e.card_legal, impossible_count]

/-- An actual generated, publicly mixed module matrix has exactly two legal
integer answers for the parity verifier, at every generated parameter index. -/
theorem generated_xor_count (N : Nat)
    (Z : Matrix (xorPredicate.GeneratedIdentity N) (xorPredicate.GeneratedFiller N)
      (RingEncoding.Rq (xorPredicate.compilerParameters N).q 256))
    (steps : List (CompilerMixing.RowShearStep
      (RingEncoding.Rq (xorPredicate.compilerParameters N).q 256) (xorPredicate.GeneratedRow N)))
    (pi : Equiv.Perm (xorPredicate.GeneratedColumn N))
    (signs : xorPredicate.GeneratedColumn N → Bool) :
    @Fintype.card {z // xorPredicate.GeneratedComp N Z steps pi signs z}
      (xorPredicate.exactGeneratedCompiler N Z steps pi signs).legalFintype = 2 :=
  xor_answer_count (xorPredicate.exactGeneratedCompiler N Z steps pi signs)

theorem generated_and_count (N : Nat)
    (Z : Matrix (andPredicate.GeneratedIdentity N) (andPredicate.GeneratedFiller N)
      (RingEncoding.Rq (andPredicate.compilerParameters N).q 256))
    (steps : List (CompilerMixing.RowShearStep
      (RingEncoding.Rq (andPredicate.compilerParameters N).q 256) (andPredicate.GeneratedRow N)))
    (pi : Equiv.Perm (andPredicate.GeneratedColumn N))
    (signs : andPredicate.GeneratedColumn N → Bool) :
    @Fintype.card {z // andPredicate.GeneratedComp N Z steps pi signs z}
      (andPredicate.exactGeneratedCompiler N Z steps pi signs).legalFintype = 1 :=
  and_answer_count (andPredicate.exactGeneratedCompiler N Z steps pi signs)

theorem generated_impossible_count (N : Nat)
    (Z : Matrix (impossiblePredicate.GeneratedIdentity N) (impossiblePredicate.GeneratedFiller N)
      (RingEncoding.Rq (impossiblePredicate.compilerParameters N).q 256))
    (steps : List (CompilerMixing.RowShearStep
      (RingEncoding.Rq (impossiblePredicate.compilerParameters N).q 256) (impossiblePredicate.GeneratedRow N)))
    (pi : Equiv.Perm (impossiblePredicate.GeneratedColumn N))
    (signs : impossiblePredicate.GeneratedColumn N → Bool) :
    @Fintype.card {z // impossiblePredicate.GeneratedComp N Z steps pi signs z}
      (impossiblePredicate.exactGeneratedCompiler N Z steps pi signs).legalFintype = 0 :=
  impossible_answer_count (impossiblePredicate.exactGeneratedCompiler N Z steps pi signs)

def noClauses : Empty → Clause Unit := Empty.elim
def noPins : Empty → Int := Empty.elim

def unsaturatedAnswer : Answer (ExtendedVar Unit Empty) Empty Empty (Fin 2) where
  positive _ _ := 1
  negative _ k := if k = 0 then 0 else -1
  pins := Empty.elim
  filler := Empty.elim

theorem unsaturated_answer_is_short :
    compileRelation noClauses noPins 0 17 2 unsaturatedAnswer := by
  unfold compileRelation
  decide

theorem unsaturated_answer_is_not_canonical :
    unsaturatedAnswer ≠ forward noClauses noPins 0 (extract unsaturatedAnswer 0) := by
  intro h
  have hc := congrArg (fun a => a.positive (.inl ()) (1 : Fin 2)) h
  norm_num [unsaturatedAnswer, forward, constantCoeff] at hc

end NuSeal.CompilerBijectionExamples
