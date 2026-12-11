import Theoretical.Machines.Core.ClockedModel
import Theoretical.Games.GameModel
import Mathlib.Data.Fintype.EquivFin

namespace NPOracle

open TwoProverGame

namespace GameDAG

abbrev Feature (q₁ q₂ : Nat) := Unit ⊕ (Fin q₁ ⊕ Fin q₂)
abbrev Reply (a₁ a₂ : Nat) := (Fin a₁ × Bool) ⊕ (Fin a₂ × Bool)

abbrev Game (r q₁ q₂ a₁ a₂ : Nat) :=
  TwoProverGame (Fin (2 ^ r)) (Transcript q₁) (Transcript q₂) (Transcript a₁) (Transcript a₂)

abbrev GameRecord (r a₁ a₂ : Nat) :=
  Record (Fin (2 ^ r)) (Transcript a₁) (Transcript a₂)

abbrev queryCount (r q₁ q₂ a₁ a₂ : Nat) : Nat :=
  r + 1 + (Fintype.card (Feature q₁ q₂) + Fintype.card (Reply a₁ a₂))

abbrev GameTrace (r q₁ q₂ a₁ a₂ : Nat) :=
  ClockedLayout.Trace (r + 1) (Fintype.card (Feature q₁ q₂)) (Fintype.card (Reply a₁ a₂))

variable {r q₁ q₂ a₁ a₂ : Nat}

noncomputable abbrev featureIndex (i : Feature q₁ q₂) := Fintype.equivFin (Feature q₁ q₂) i
noncomputable abbrev replyIndex (i : Reply a₁ a₂) := Fintype.equivFin (Reply a₁ a₂) i

def guards : Reply a₁ a₂ → Feature q₁ q₂ → Prop
  | _, .inl _ => True
  | .inl _, .inr (.inl _) => True
  | .inr _, .inr (.inr _) => True
  | _, _ => False

noncomputable def guardIndex (i : Fin (Fintype.card (Reply a₁ a₂)))
    (j : Fin (Fintype.card (Feature q₁ q₂))) : Prop :=
  guards ((Fintype.equivFin (Reply a₁ a₂)).symm i) ((Fintype.equivFin (Feature q₁ q₂)).symm j)

noncomputable def graph (r q₁ q₂ a₁ a₂ : Nat) :=
  ClockedLayout.graph (c := r + 1) (guardIndex (a₁ := a₁) (a₂ := a₂) (q₁ := q₁) (q₂ := q₂))

def clockCode (tape : Fin (2 ^ r)) (phase : Bool) : Transcript (r + 1) :=
  binaryTranscript (r + 1) (2 * tape.val + if phase then 1 else 0)

def featureBits (game : Game r q₁ q₂ a₁ a₂) (tape : Fin (2 ^ r)) : Feature q₁ q₂ → Bool
  | .inl _ => true
  | .inr (.inl i) => game.question₁ tape i
  | .inr (.inr i) => game.question₂ tape i

def replyBits (rec : GameRecord r a₁ a₂) : Reply a₁ a₂ → Bool
  | .inl i => dualRail rec.reply₁ i
  | .inr i => dualRail rec.reply₂ i

noncomputable def encode (game : Game r q₁ q₂ a₁ a₂) (rec : GameRecord r a₁ a₂) :
    GameTrace r q₁ q₂ a₁ a₂ :=
  ClockedLayout.assemble (clockCode rec.tape false)
    (fun i => featureBits game rec.tape ((Fintype.equivFin (Feature q₁ q₂)).symm i))
    (fun i => replyBits rec ((Fintype.equivFin (Reply a₁ a₂)).symm i))

def separator (tape : Fin (2 ^ r)) : GameTrace r q₁ q₂ a₁ a₂ :=
  ClockedLayout.assemble (clockCode tape true) (fun _ => false) (fun _ => false)

def Accepting (game : Game r q₁ q₂ a₁ a₂) (x : GameTrace r q₁ q₂ a₁ a₂) : Prop :=
  ∃ rec, game.AcceptedRecord rec ∧ x = encode game rec

noncomputable def output (game : Game r q₁ q₂ a₁ a₂) (x : GameTrace r q₁ q₂ a₁ a₂) : Bool :=
  @decide (Accepting game x) (Classical.propDecidable _)

end GameDAG

end NPOracle
