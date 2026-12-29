import Statement.Bounds.EdgeCapacity.ReadingData

/-! # The three sets of costs at a fixed capacity -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

def benchmark [Fintype V] (F : Coeff) (G : V → V → Prop) (b k t : ℕ) : ℝ :=
  max 0 (1 - strict F G / ((k : ℝ)/b)) / (t+2 : ℝ)

def rankSet [Fintype V] (F : Coeff) (G : V → V → Prop) (b k n t p : ℕ) : Set ℝ :=
  {a | ∃ (d : ℕ) (P : Square d), Measured F G b k n t p P ∧ a = rankValue P}

def traceSet [Fintype V] (F : Coeff) (G : V → V → Prop) (b k n t p : ℕ) : Set ℝ :=
  {a | ∃ (d : ℕ) (P : Square d), Measured F G b k n t p P ∧ a = mass P}

def coordSet [Fintype V] (F : Coeff) (G : V → V → Prop) (b k n t p : ℕ) : Set ℝ :=
  {a | ∃ (d : ℕ) (P : Square d), Measured F G b k n t p P ∧ coordinate P ∧ a = mass P}

end BoundaryDomains.Bounds.Capacity
