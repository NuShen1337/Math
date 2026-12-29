import Statement.Foundations.FiniteTestLoops.LoopFrame

/-! # Reading a fixed finite label by its equality tests -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

def Known (S : Frame A) (v : A → B) : Prop :=
  ∀ b, Test S (fun a => v a = b)

end BoundaryDomains.Bounded
