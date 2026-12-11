import Theoretical.Witness.ProbabilityModel

namespace NPOracle

structure TwoProverGame (Tape Q₁ Q₂ A₁ A₂ : Type) where
  question₁ : Tape → Q₁
  question₂ : Tape → Q₂
  accept : Tape → A₁ → A₂ → Bool

namespace TwoProverGame

variable {Tape Q₁ Q₂ A₁ A₂ : Type}

abbrev Strategies (Q₁ Q₂ A₁ A₂ : Type) := (Q₁ → A₁) × (Q₂ → A₂)

noncomputable def acceptedCount [Fintype Tape] (game : TwoProverGame Tape Q₁ Q₂ A₁ A₂)
    (s : Strategies Q₁ Q₂ A₁ A₂) : Nat :=
  eventCount Tape fun t => game.accept t (s.1 (game.question₁ t)) (s.2 (game.question₂ t)) = true

def OptimalCount [Fintype Tape] (game : TwoProverGame Tape Q₁ Q₂ A₁ A₂) (v : Nat) : Prop :=
  (∃ s, game.acceptedCount s = v) ∧ ∀ s, game.acceptedCount s ≤ v

structure Record (Tape A₁ A₂ : Type) where
  tape : Tape
  reply₁ : A₁
  reply₂ : A₂

def AcceptedRecord (game : TwoProverGame Tape Q₁ Q₂ A₁ A₂) (r : Record Tape A₁ A₂) : Prop :=
  game.accept r.tape r.reply₁ r.reply₂ = true

def ReplyConsistent (game : TwoProverGame Tape Q₁ Q₂ A₁ A₂)
    (r t : Record Tape A₁ A₂) : Prop :=
  (game.question₁ r.tape = game.question₁ t.tape → r.reply₁ = t.reply₁) ∧
  (game.question₂ r.tape = game.question₂ t.tape → r.reply₂ = t.reply₂)

def CompatibleRecords {N : Nat} (game : TwoProverGame (Fin N) Q₁ Q₂ A₁ A₂)
    (m : Nat) : Prop :=
  ∃ r : Fin m → Record (Fin N) A₁ A₂, (∀ i, game.AcceptedRecord (r i)) ∧
    (∀ i j, i < j → (r i).tape < (r j).tape ∧ game.ReplyConsistent (r i) (r j))

def dualRail {a : Nat} (x : Transcript a) (j : Fin a × Bool) : Bool :=
  if j.2 then !x j.1 else x j.1

/-- Reveal the label of the subgame to both provers. -/
def publicMix {I : Type} (games : I → TwoProverGame Tape Q₁ Q₂ A₁ A₂) :
    TwoProverGame (I × Tape) (I × Q₁) (I × Q₂) A₁ A₂ where
  question₁ it := (it.1, (games it.1).question₁ it.2)
  question₂ it := (it.1, (games it.1).question₂ it.2)
  accept it a b := (games it.1).accept it.2 a b

end TwoProverGame

end NPOracle
