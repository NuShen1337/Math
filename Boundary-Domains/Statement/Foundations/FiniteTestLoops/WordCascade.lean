import Statement.Foundations.FiniteTestLoops.LoopWord

/-! # Writing a variable number of adjacent blocks -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

def blocks (n : ℕ) (b : ℕ → List Bool) : List Bool :=
  (List.ofFn fun i : Fin n => b i.val).flatten

end BoundaryDomains.Bounded
