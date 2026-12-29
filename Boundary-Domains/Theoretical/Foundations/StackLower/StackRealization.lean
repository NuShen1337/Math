import Theoretical.Foundations.StackLower.StackOutput

/-! # Polynomial time on one fixed machine with binary stacks -/

namespace BoundaryDomains.Bounded.Stack

open Finset Turing TM2

theorem Can.binary_tm2 {A B : Type} {u : A → List Bool} {v : B → List Bool} {f : A → B}
    (h : Can (fun a => (u a).length) (fun a => put blank 0 (u a))
      (fun a => put blank 1 (v (f a)))) :
    ∃ M : Turing.TM2ComputableInPolyTime u v f,
      M.tm.k₀ ≠ M.tm.k₁ ∧ M.tm.σ = Option Bool ∧ ∀ i, M.tm.Γ i = Bool := by
  obtain ⟨c,p,hr⟩ := h
  choose k hk he using hr
  refine ⟨{ tm := c.machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := p+1
            outputsFun := ?_ },Layout.distinct_io c.layout,rfl,fun _ => rfl⟩
  intro a
  change TM2OutputsInTime c.machine (List.map id (u a))
    (some (List.map id (v (f a)))) ((p+1).eval (u a).length)
  erw [List.map_id (l := u a),List.map_id (l := v (f a)),Polynomial.eval_add,Polynomial.eval_one]
  exact ⟨⟨k a+1,(he a).output⟩,Nat.add_le_add_right (hk a) 1⟩

theorem Can.tm2 {A B : Type} {u : A → List Bool} {v : B → List Bool} {f : A → B}
    (h : Can (fun a => (u a).length) (fun a => put blank 0 (u a))
      (fun a => put blank 1 (v (f a)))) :
    Nonempty (Turing.TM2ComputableInPolyTime u v f) := by
  obtain ⟨M,_⟩ := Can.binary_tm2 (f := f) (v := v) h
  exact ⟨M⟩

end BoundaryDomains.Bounded.Stack
