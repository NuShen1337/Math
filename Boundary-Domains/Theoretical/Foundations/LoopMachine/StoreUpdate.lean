import Statement.Foundations.LoopMachine.StackCommand

/-! # Reading and reusing an individual stack -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {i j : ℕ} {s : Store} {u v : Bits}

theorem put_here (s : Store) (i : ℕ) (v : Bits) : put s i v i = v := by
  simp [put]

theorem put_there (h : j ≠ i) (s : Store) (v : Bits) : put s i v j = s j := by
  simp [put,h]

theorem put_twice (s : Store) (i : ℕ) (u v : Bits) : put (put s i u) i v = put s i v := by
  funext j
  by_cases h : j = i <;> simp [put,h]

theorem put_back (h : s i = v) : put s i v = s := by
  funext j
  by_cases e : j = i
  · subst j
    exact (put_here _ _ _).trans h.symm
  · exact put_there e s v

theorem put_swap (h : i ≠ j) (s : Store) (u v : Bits) :
    put (put s i u) j v = put (put s j v) i u := by
  funext k
  by_cases e : k = i
  · subst k
    simp [put,h]
  · simp [put,e]

end BoundaryDomains.Bounded.Stack
