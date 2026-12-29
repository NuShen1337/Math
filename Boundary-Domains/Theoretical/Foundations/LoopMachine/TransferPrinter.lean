import Theoretical.Foundations.LoopMachine.ListPrinter
import Theoretical.Foundations.StackLower.StackRealization

/-! # A finite Boolean stack machine for every bounded printer -/

namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B : Type} {u : A → List Bool} {v : B → List Bool} {f : A → B}

theorem Printer.stack (P : Printer) (w : A → List Bool) :
    Stack.Can (fun x => (w x).length) (fun x => Stack.put Stack.blank 0 (w x))
      (fun x => Stack.put Stack.blank 1 (P.run (w x))) := by
  have hv := Stack.print_words P (Stack.available_input w)
  apply hv.2.thenDo
  have hb : Stack.Small (Stack.input w).mass
      (fun x => ((Stack.input w).assign (fun y => P.run (w y)) x 0).length) := by
    simp only [Stack.Frame.assign, Stack.input,Stack.put_there (by decide : 0 ≠ 1),
      Stack.put_here]
    exact Stack.Small.base _
  apply (Stack.Can.clear hb).finish
  intro x
  simp only [Stack.Frame.assign, Stack.input]
  rw [Stack.put_swap (by decide : 1 ≠ 0),Stack.put_twice]
  exact congrArg (fun s => Stack.put s 1 (P.run (w x)))
    (Stack.put_back (s := Stack.blank) (i := 0) rfl)

theorem Transduces.stack (h : Transduces u (fun a => v (f a))) :
    Stack.Can (fun a => (u a).length) (fun a => Stack.put Stack.blank 0 (u a))
      (fun a => Stack.put Stack.blank 1 (v (f a))) := by
  obtain ⟨P,_,_,hp⟩ := h
  apply (P.stack u).finish
  intro a
  rw [hp]

theorem Transduces.tm2 (h : Transduces u (fun a => v (f a))) :
    Nonempty (Turing.TM2ComputableInPolyTime u v f) :=
  Stack.Can.tm2 (Transduces.stack h)

theorem Transduces.finite_alphabet (h : Transduces u (fun a => v (f a))) :
    ∃ M : Turing.TM2ComputableInPolyTime u v f,
      M.tm.k₀ ≠ M.tm.k₁ ∧ M.tm.σ = Option Bool ∧ ∀ i, M.tm.Γ i = Bool :=
  Stack.Can.binary_tm2 (Transduces.stack h)

end BoundaryDomains.Bounded
