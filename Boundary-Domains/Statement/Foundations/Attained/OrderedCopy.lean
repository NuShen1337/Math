import Statement.Foundations.Attained.SignCode

/-! # Order-preserving changes of coordinates for signed systems -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

structure Aligned [LinearOrder V] [LinearOrder W] (e : V ≃o W)
    (R : Signs V) (S : Signs W) (g : Word V → Bool) (h : Word W → Bool) : Prop where
  positive : ∀ i j, R.pos i j ↔ S.pos (e i) (e j)
  negative : ∀ i j, R.neg i j ↔ S.neg (e i) (e j)
  eval : ∀ x, g (x ∘ e) = h x

end BoundaryDomains.Attained
