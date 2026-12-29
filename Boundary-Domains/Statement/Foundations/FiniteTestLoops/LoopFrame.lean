import Statement.Foundations.FiniteTestLoops.LoopCost

/-! # Expressions over a parameterized input tape -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type}

abbrev Frame (A : Type) := A → Tape

def base (e : A → List Bool) : Frame A := fun a => initial (e a)

def extend (S : Frame A) : Frame (A × ℕ) := fun x => (S x.1).push x.2

def Quick (S : Frame A) (f : A → ℕ) : Prop :=
  ∃ c : Code, ∀ a, c.eval (S a) = f a

def marker (p : A → Prop) (a : A) := if p a then 1 else 0

def Test (S : Frame A) (p : A → Prop) : Prop := Quick S (marker p)

def Pull (S : Frame A) (T : Frame B) (f : B → A) : Prop :=
  (∀ b, (S (f b)).word = (T b).word) ∧ ∀ i, Quick T (fun b => (S (f b)).atSlot i)

end BoundaryDomains.Bounded
