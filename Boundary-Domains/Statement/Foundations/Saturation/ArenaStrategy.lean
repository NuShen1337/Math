import Statement.Foundations.Saturation.ArenaGraph
import Statement.Foundations.Reader.CliqueData

/-! # Tracial game loss and the two game inputs -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

abbrev Strategy (m n d : ℕ) := Fin m → Table (Fin n) d

structure Measurement (M : Strategy m n d) : Prop where
  clique : ∀ x, Clique (M x)
  full : ∀ x, ∑ a, M x a = 1

variable (G : Arena m n)

def Arena.cost (M : Strategy m n d) (x y : Fin m) (a b : Fin n) : ℝ :=
  if G.bad x y a b then (M x a * M y b).trace.re else 0

def Arena.lossAt (M : Strategy m n d) (x y : Fin m) : ℝ :=
  (∑ a, ∑ b, G.cost M x y a b) / d

def Arena.loss (M : Strategy m n d) : ℝ :=
  ∑ x, ∑ y, (G.weight x y : ℝ) * G.lossAt M x y

/-- Pairwise commutation is needed only on the tested, forbidden pairs. -/
def Arena.compatible (M : Strategy m n d) : Prop :=
  ∀ x y a b, G.rejects x y a b → Commute (M x a) (M y b)

def Arena.approaches : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d, 0 < d ∧ ∃ M : Strategy m n d,
    Measurement M ∧ G.compatible M ∧ G.loss M ≤ ε

def Arena.sound (ε : ℝ) : Prop :=
  ∀ d, 0 < d → ∀ M : Strategy m n d, Measurement M → ε ≤ G.loss M

/-- T is the vector of a nonzero consistent bipartite strategy written as
a matrix. Each forbidden answer pair has zero joint amplitude. -/
def Arena.perfect : Prop :=
  ∃ d, ∃ M : Strategy m n d, Measurement M ∧ ∃ T : Square d, T ≠ 0 ∧
    (∀ x a, M x a * T = T * (M x a)ᵀ) ∧
    ∀ x y a b, G.rejects x y a b → M x a * T * (M y b)ᵀ = 0

end BoundaryDomains.Saturation
