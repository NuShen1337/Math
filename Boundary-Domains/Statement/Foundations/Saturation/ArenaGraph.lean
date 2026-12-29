import Statement.Foundations.Experiments.JoinData

/-! # Question cliques and one extra test for forbidden diagonal answers -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

/-- A finite game with a rational distribution. The two question lists may
occupy disjoint subsets of the same index type. -/
structure Arena (m n : ℕ) where
  weight : Fin m → Fin m → ℚ
  bad : Fin m → Fin m → Fin n → Fin n → Bool
  questions : 0 < m
  answers : 0 < n
  nonneg : ∀ x y, 0 ≤ weight x y
  total : ∑ x, ∑ y, weight x y = 1

abbrev Node (m n : ℕ) := Option (Fin m × Fin n)

variable (G : Arena m n)

def Arena.rejects (x y : Fin m) (a b : Fin n) : Prop :=
  0 < G.weight x y ∧ G.bad x y a b = true

/-- The extra question has one answer. Its edges test every illegal diagonal
answer. This also handles questions with no legal diagonal answer. -/
def Arena.test : Node m n → Node m n → Prop
  | none, some (x,a) => G.rejects x x a a
  | some (x,a), some (y,b) => x = y ∨ G.rejects x y a b
  | _, none => False

def Arena.graph : SimpleGraph (Node m n) where
  Adj u v := u ≠ v ∧ (G.test u v ∨ G.test v u)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def cliqueNumber : Node m n → Fin (m+1)
  | none => 0
  | some (x,_) => x.succ

def HasPartition (X : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ c : V → Fin m, Function.Surjective c ∧ ∀ u v, u ≠ v → c u = c v → X.Adj u v

def Saturated [Fintype V] (X : SimpleGraph V) (m : ℕ) (φ : Prop) : Prop :=
  HasPartition X m ∧ strict .complex X.Adj ≤ soft .complex X.Adj ∧
  soft .complex X.Adj ≤ m ∧
  (φ → strict .complex X.Adj = m ∧ soft .complex X.Adj = m) ∧
  (¬φ → soft .complex X.Adj < m)

end BoundaryDomains.Saturation
