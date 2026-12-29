import Statement.Foundations.Attained.OddTarget

/-! # The two external graph homomorphism results used in Volume I -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

/-- Ciardo, Hebbeker, Joubert, Kreiß and Mottet, Corollary 6.4, specialized
to the non-oracular odd graph on pairs from a five-element set. -/
def OddHardness : Prop :=
  ∀ p : ℕ → Prop, Lists Zero p → ManyOne p (maps oddThree)

/-- Ciardo, Joubert and Mottet, Proposition 103, for the non-oracular five-cycle. -/
def CycleUndecidable : Prop :=
  ¬Computes Zero (maps fiveCycle)

end BoundaryDomains.Attained
