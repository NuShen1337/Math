import Statement.Bounds.EdgeValue.PriceData

/-! # Sampling the two endpoint values at positive rational capacities -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

variable [Fintype V]

structure Schedule (F : Coeff) (G : V → V → Prop) (p : ℕ) where
  pad : ℕ → ℕ → ℕ
  length : ℕ → ℕ → ℕ
  setup : ∀ b k, 0 < b → 0 < k → Setup G b k (pad b k) (length b k)
  rate : ∀ b k, Tariff G b k (pad b k)
  priced : ∀ b k, 0 < b → 0 < k → Priced F G b k (pad b k) (length b k) p (rate b k)

def Included (S : Schedule F G p) (b k : ℕ) : Prop :=
  0 < b ∧ 0 < k ∧ sInf (traceSet F G b k (S.pad b k) (S.length b k) p) = 0

def gains (S : Schedule F G p) : Set ℝ :=
  {y | ∃ b k, Included S b k ∧ y = (k : ℝ)/b * (S.length b k + 2 : ℝ) *
    sInf (amounts F G b k (S.pad b k) (S.length b k) p (S.rate b k) adjusted)}

def BoundedApproach (S : Schedule F G p) (b k : ℕ) : Prop :=
  ∃ (D : ℕ → ℕ) (T : ∀ i, Table (Board G b k (S.pad b k)) (D i)) (B : ℝ),
    (∀ i, Valid F G b k (S.pad b k) (S.length b k) p (T i)) ∧
    (∀ i, S.rate b k (D i) (T i) ≤ B) ∧
    Tendsto (fun i => mass (reading G b k (S.pad b k) (S.length b k) (T i))) atTop (𝓝 0)

end BoundaryDomains.Bounds.Capacity
