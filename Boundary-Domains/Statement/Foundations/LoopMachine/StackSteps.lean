import Statement.Foundations.LoopMachine.StackCommand

/-! # Execution with a separate step for every guard and instruction -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

/-- Reading a stack copies its leading bit to another stack. An empty
source gives a false bit. A loop runs while its stack is nonempty. -/
inductive Runs : Command → Store → Store → ℕ → Prop where
  | pass (s : Store) : Runs .pass s s 1
  | push (s : Store) (i : ℕ) (b : Bool) :
      Runs (.push i b) s (put s i (b :: s i)) 1
  | pop (s : Store) (i : ℕ) : Runs (.pop i) s (put s i (s i).tail) 1
  | read (s : Store) (i j : ℕ) :
      Runs (.read i j) s (put s j ((s i).head?.getD false :: s j)) 1
  | seq {p q : Command} {s t u : Store} {k l : ℕ}
      (h : Runs p s t k) (g : Runs q t u l) : Runs (.seq p q) s u (1+k+l)
  | branch {p q : Command} {s t : Store} {i k : ℕ} {b : Option Bool}
      (h : Runs (if (s i).head? = b then p else q) s t k) :
      Runs (.branch i b p q) s t (1+k)
  | done {s : Store} {p : Command} {i : ℕ} (h : s i = []) :
      Runs (.loop i p) s s 1
  | next {s t u : Store} {p : Command} {i k l : ℕ} (hn : s i ≠ [])
      (h : Runs p s t k) (g : Runs (.loop i p) t u l) : Runs (.loop i p) s u (1+k+l)

end BoundaryDomains.Bounded.Stack
