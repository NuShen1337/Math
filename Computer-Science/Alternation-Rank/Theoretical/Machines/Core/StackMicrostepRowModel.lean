import Theoretical.Machines.Core.StackMicrostepFiniteModel
import Theoretical.Machines.Core.StackMicrostepWindowModel
import Theoretical.Tiling.TilingMachineSquareModel

namespace NPOracle.StackMicrostep

open GridTiling GridTiling.TapeWindow

variable {K Λ σ Choice : Type} {Γ : K → Type}

instance [Fintype K] [∀ k, Fintype (Γ k)] : Fintype (StackAction Γ) :=
  Fintype.ofEquiv (Option (K ⊕ (Σ k, Γ k))) {
    toFun := fun
      | none => .keep
      | some (.inl k) => .pop k
      | some (.inr ⟨k, x⟩) => .push k x
    invFun := fun
      | .keep => none
      | .pop k => some (.inl k)
      | .push k x => some (.inr ⟨k, x⟩)
    left_inv := by
      rintro (_ | (_ | ⟨_, _⟩)) <;> rfl
    right_inv := by
      intro a
      cases a <;> rfl }

variable [Fintype Λ] [Fintype Choice] {program : Program Γ Λ σ Choice}

structure RowHeader (program : Program Γ Λ σ Choice) where
  current : FiniteControl program
  choice : Option Choice
  following : FiniteControl program
  action : StackAction Γ

noncomputable instance [Fintype K] [Fintype σ] [∀ k, Fintype (Γ k)] :
    Fintype (RowHeader program) :=
  Fintype.ofEquiv (FiniteControl program × Option Choice × FiniteControl program × StackAction Γ)
    ⟨fun (q, c, r, a) => ⟨q, c, r, a⟩, fun h => (h.current, h.choice, h.following, h.action),
      fun _ => rfl, fun _ => rfl⟩

abbrev RowCell (program : Program Γ Λ σ Choice) := RowHeader program × Column Γ
abbrev Row (program : Program Γ Λ σ Choice) (n : Nat) := Fin (n + 1) → Window (RowCell program)

def columnWindow (w : Window (RowCell program)) : Window (Column Γ) :=
  ⟨w.left.map Prod.snd, w.center.2, w.right.map Prod.snd⟩

def firstColumn (w : Window (RowCell program)) : Prop :=
  w.left = none ∧ finitePlan program w.center.1.choice w.center.1.current w.center.2 =
    some (w.center.1.following, w.center.1.action)

def lastColumn [DecidableEq K] (w : Window (RowCell program)) : Prop :=
  w.right = none ∧ w.center.1.action.fitsEast w.center.2

def horizontal (a b : Window (RowCell program)) : Prop :=
  a.right = some b.center ∧ b.left = some a.center ∧ a.center.1 = b.center.1

def vertical [DecidableEq K] (a : Window (RowCell program)) (b : RowCell program) : Prop :=
  a.center.1.following = b.1.current ∧ a.center.1.action.localWrite (columnWindow a) = b.2

structure RowValid [DecidableEq K] {n : Nat} (row : Row program n) : Prop where
  west : firstColumn (row 0)
  east : lastColumn (row (Fin.last n))
  adjacent : ∀ i j : Fin (n + 1), i.val + 1 = j.val → horizontal (row i) (row j)

def Conforms {n : Nat} (row : Row program n) (state : State Γ Λ σ) : Prop :=
  ∀ i, (row i).center.1.current.val = state.control ∧ (row i).center.2 = stackColumns state.tapes i

def makeRow {n : Nat} (header : RowHeader program) (tapes : Stacks Γ) : Row program n :=
  atCell (fun i => (header, stackColumns tapes i))

end NPOracle.StackMicrostep
