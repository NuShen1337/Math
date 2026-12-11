import Theoretical.Witness.ProbabilityModel

namespace NPOracle.AdaptiveParityFlatten

structure Program (q : Nat) (width : Fin q → Nat) where
  accepts : (i : Fin q) → History i → Transcript (width i) → Bool
  output : Transcript q → Bool

def past {q : Nat} (guesses : Transcript q) (i : Fin q) : History i :=
  fun j => guesses ⟨j.val, j.isLt.trans i.isLt⟩

noncomputable def response {q : Nat} {width : Fin q → Nat}
    (program : Program q width) (i : Fin q) (history : History i) : Bool :=
  (eventCount (Transcript (width i)) (fun witness => program.accepts i history witness = true)) % 2 == 1

noncomputable def truthfulPrefix {q : Nat} {width : Fin q → Nat} (program : Program q width) :
    (length : Nat) → length ≤ q → Transcript length
  | 0, _ => fun i => i.elim0
  | length + 1, h =>
    let previous := truthfulPrefix program length (Nat.le_of_succ_le h)
    Fin.snoc previous (response program ⟨length, h⟩ previous)

noncomputable def truthfulReplies {q : Nat} {width : Fin q → Nat} (program : Program q width) : Transcript q :=
  truthfulPrefix program q le_rfl

def consistent {q : Nat} {width : Fin q → Nat} (program : Program q width) (guesses : Transcript q) : Prop :=
  ∀ i, guesses i = response program i (past guesses i)

abbrev BlockWitnesses {q : Nat} (width : Fin q → Nat) := (i : Fin q) → Bool × Transcript (width i)

def zeros (n : Nat) : Transcript n := fun _ => false

def validBlock {n : Nat} (accepts : Transcript n → Bool) (guess : Bool) (block : Bool × Transcript n) : Prop :=
  if block.1 then accepts block.2 = true else guess = false ∧ block.2 = zeros n

/-- Guess the full transcript and give one block per query. A negative
guess contributes a single additional, canonical dummy witness, so each
block has odd multiplicity exactly for a truthful guess. -/
def flatAccepts {q : Nat} {width : Fin q → Nat} (program : Program q width)
    (data : Transcript q × BlockWitnesses width) : Prop :=
  program.output data.1 = true ∧ ∀ i, validBlock (program.accepts i (past data.1 i)) (data.1 i) (data.2 i)

end NPOracle.AdaptiveParityFlatten
