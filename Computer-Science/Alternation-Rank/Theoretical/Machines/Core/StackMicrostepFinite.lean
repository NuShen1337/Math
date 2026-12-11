import Theoretical.Machines.Core.StackMicrostepFiniteModel

namespace NPOracle.StackMicrostep

open Turing

variable {K Λ σ Choice : Type} {Γ : K → Type} [Fintype Λ] [Fintype Choice]

omit [Fintype Λ] in
private theorem code_mem_own (s : TM2.Stmt Γ Λ σ) : s ∈ substatements s := by
  classical
  cases s <;> simp [substatements]

theorem program_statement (program : Program Γ Λ σ Choice) (choice : Choice) (l : Λ) :
    program choice l ∈ programStatements program := by
  classical
  exact Finset.mem_biUnion.mpr ⟨(choice, l), Finset.mem_univ _, code_mem_own _⟩

omit [Fintype Λ] in
private theorem proper_substatement (s : TM2.Stmt Γ Λ σ) {inner : TM2.Stmt Γ Λ σ}
    (inside : inner ∈ substatements s) : substatements inner ⊆ substatements s := by
  classical
  induction s with
  | push k f n ih | peek k f n ih | pop k f n ih | load f n ih =>
    rw [substatements] at inside ⊢
    rcases Finset.mem_insert.mp inside with rfl | belongs
    · rw [substatements]
    · exact (ih belongs).trans (Finset.subset_insert _ _)
  | branch f yes no ihYes ihNo =>
    rw [substatements] at inside ⊢
    rcases Finset.mem_insert.mp inside with rfl | belongs
    · rw [substatements]
    · rcases Finset.mem_union.mp belongs with left | right
      · exact (ihYes left).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      · exact (ihNo right).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | goto f | halt =>
    simp only [substatements, Finset.mem_singleton] at inside
    subst inner
    exact Finset.Subset.rfl

private theorem in_program_from_substatement (program : Program Γ Λ σ Choice)
    {outer inner : TM2.Stmt Γ Λ σ} (outer_mem : outer ∈ programStatements program)
    (inner_mem : inner ∈ substatements outer) : inner ∈ programStatements program := by
  classical
  obtain ⟨index, present, inside⟩ := Finset.mem_biUnion.mp outer_mem
  exact Finset.mem_biUnion.mpr ⟨index, present, proper_substatement _ inside inner_mem⟩

theorem plan_supported (program : Program Γ Λ σ Choice) (choice : Option Choice)
    (q : Control Γ Λ σ) (head : Heads Γ) (ok : q.phase.supported program)
    {next : Control Γ Λ σ} {action : StackAction Γ}
    (step : plan program choice q head = some (next, action)) : next.phase.supported program := by
  classical
  obtain ⟨phase, r⟩ := q
  cases phase with
  | ready label =>
    cases label with
    | none =>
      cases step
      trivial
    | some l =>
      cases choice with
      | none => cases step
      | some c =>
        cases step
        exact program_statement program c l
  | execute code =>
    have member : code ∈ programStatements program := ok
    cases code with
    | push k f s | peek k f s | pop k f s | load f s =>
      cases step
      exact in_program_from_substatement program member (by simp [substatements, code_mem_own])
    | goto f | halt =>
      cases step
      trivial
    | branch f yes no =>
      cases hb : f r <;> simp [plan, hb] at step <;> obtain ⟨rfl, _⟩ := step <;>
        exact in_program_from_substatement program member (by simp [substatements, code_mem_own])

theorem finite_plan_correct (program : Program Γ Λ σ Choice) (choice : Option Choice)
    (q : FiniteControl program) (head : Heads Γ) :
    (finitePlan program choice q head).map (fun p => (p.1.val, p.2)) =
      plan program choice q.val head := by
  unfold finitePlan
  cases eq : plan program choice q.val head with
  | none => rfl
  | some result =>
    obtain ⟨next, action⟩ := result
    have valid := plan_supported program choice q.val head q.property eq
    simp only [Option.bind_some, dite_eq_left valid, Option.map_some]

end NPOracle.StackMicrostep
