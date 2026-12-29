import Statement.Foundations.Clipping.UnionData

/-! # The halting graph, independent branch and terminal clique -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

/-- The guarantees about the expanded finite game used for resource questions.
The compiler and its fixed-window estimates are proved separately. -/
structure Constant [Fintype V] (X : SimpleGraph V) (m : ℕ) (h : Prop) : Prop where
  cap_pos : 0 < m
  size_pos : 0 < Fintype.card V
  upper : ∀ z : ℝ, 0 ≤ z → 16 * (Fintype.card V : ℝ) * z ≤ 1 →
    envelope .complex X.Adj z ≤ m
  yes : h → ∃ d, 0 < d ∧ optimum .complex X.Adj d 0 = m
  no : ¬h → ∀ z : ℝ, 0 ≤ z → 16 * (Fintype.card V : ℝ) * z ≤ 1 →
    envelope .complex X.Adj z ≤ (m:ℝ) - 1/2 + 1/16

def base (X : SimpleGraph V) (m : ℕ) :=
  graphJoin (Clip.repeatGraph X 8) (⊥ : SimpleGraph (Fin (8*m-3)))

def padded (X : SimpleGraph V) (m p : ℕ) :=
  graphJoin (base X m) (⊤ : SimpleGraph (Fin p))

def baseSize [Fintype V] (_X : SimpleGraph V) (m : ℕ) :=
  8 * Fintype.card V + (8*m-3)

def capValue (m : ℕ) (h : Prop) : ℝ :=
  if h then 8 * (m:ℝ) else 8 * (m:ℝ) - 3

end BoundaryDomains.Saturation
