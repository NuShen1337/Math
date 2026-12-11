import Theoretical.Machines.Core.StackMicrostepModel
import Mathlib.Data.Finset.Union

namespace NPOracle.StackMicrostep

open Turing

variable {K Λ σ Choice : Type} {Γ : K → Type}

/-- The control stores only a substatement of one of the fixed program's
instructions. Functions attached to statement constructors are kept intact. -/
noncomputable def substatements (code : TM2.Stmt Γ Λ σ) : Finset (TM2.Stmt Γ Λ σ) := by
  classical
  exact match code with
  | .push _ _ next | .peek _ _ next | .pop _ _ next | .load _ next =>
    insert code (substatements next)
  | .branch _ yes no => insert code (substatements yes ∪ substatements no)
  | .goto _ | .halt => {code}
termination_by structural code

noncomputable def programStatements [Fintype Λ] [Fintype Choice] (program : Program Γ Λ σ Choice) :
    Finset (TM2.Stmt Γ Λ σ) := by
  classical
  exact (Finset.univ : Finset (Choice × Λ)).biUnion (fun i => substatements (program i.1 i.2))

def Phase.supported [Fintype Λ] [Fintype Choice] (program : Program Γ Λ σ Choice) : Phase Γ Λ σ → Prop
  | .ready _ => True
  | .execute code => code ∈ programStatements program

abbrev FiniteControl [Fintype Λ] [Fintype Choice] (program : Program Γ Λ σ Choice) :=
  {q : Control Γ Λ σ // q.phase.supported program}

noncomputable instance [Fintype Λ] [Fintype σ] [Fintype Choice] (program : Program Γ Λ σ Choice) :
    Fintype (FiniteControl program) := by
  let e : ((Option Λ ⊕ {s // s ∈ programStatements program}) × σ) ≃ FiniteControl program := {
    toFun pair :=
      match pair.1 with
      | .inl l => ⟨⟨.ready l, pair.2⟩, trivial⟩
      | .inr s => ⟨⟨.execute s.val, pair.2⟩, s.property⟩
    invFun q :=
      match h : q.val.phase with
      | .ready l => (.inl l, q.val.register)
      | .execute s => (.inr ⟨s, by simpa only [h, Phase.supported] using q.property⟩, q.val.register)
    left_inv := by intro ⟨l, r⟩; cases l <;> rfl
    right_inv := by intro ⟨⟨q, r⟩, h⟩; cases q <;> rfl }
  exact Fintype.ofEquiv _ e

noncomputable def finitePlan [Fintype Λ] [Fintype Choice] (program : Program Γ Λ σ Choice)
    (choice : Option Choice) (q : FiniteControl program) (heads : Heads Γ) :
    Option (FiniteControl program × StackAction Γ) := by
  classical
  exact (plan program choice q.val heads).bind fun (next, action) =>
    if valid : next.phase.supported program then some (⟨next, valid⟩, action) else none

end NPOracle.StackMicrostep
