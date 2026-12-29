import Statement.Bounds.EdgeValue.TailData

/-! # Prices may depend on the entire configuration -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

variable [Fintype V]

abbrev Board (G : V → V → Prop) (b k n : ℕ) := Network (listFor G b k n)

abbrev Tariff (G : V → V → Prop) (b k n : ℕ) := ∀ d : ℕ, Table (Board G b k n) d → ℝ

def reading (G : V → V → Prop) (b k n t : ℕ) (T : Table (Board G b k n) d) :=
  compress t k (T (leftNode (listFor G b k n))) (T (rightNode (listFor G b k n)))

def Valid (F : Coeff) (G : V → V → Prop) (b k n t p : ℕ) (T : Table (Board G b k n) d) : Prop :=
  0 < d ∧ localized p (reading G b k n t T) ∧ Full (layout (listFor G b k n)) F T ∧
    coordinate (T (leftNode (listFor G b k n))) ∧
    Entries .rational (T (rightNode (listFor G b k n)))

def Priced (F : Coeff) (G : V → V → Prop) (b k n t p : ℕ) (H : Tariff G b k n) : Prop :=
  ∀ d (T : Table (Board G b k n) d), Valid F G b k n t p T →
    determinantFee p (reading G b k n t T) ≤ H d T ∧
      (coordinate (reading G b k n t T) → H d T = 0)

def amounts (F : Coeff) (G : V → V → Prop) (b k n t p : ℕ)
    (H : Tariff G b k n) (f : ℝ → ℝ → ℝ) : Set ℝ :=
  {x | ∃ (d : ℕ) (T : Table (Board G b k n) d), Valid F G b k n t p T ∧
    x = f (mass (reading G b k n t T)) (H d T)}

def naturalFee (G : V → V → Prop) (b k n t p : ℕ) : Tariff G b k n :=
  fun _ T => determinantFee p (reading G b k n t T)

end BoundaryDomains.Bounds.Capacity
