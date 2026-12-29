import Statement.Bounds.KernelPacking.CapacityData

/-! # Injective assignment of input coordinates to basis columns -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

abbrev Places (b : ℕ) (m : V → ℕ) := Σ i : V, Fin b × Fin (m i)

abbrev Allocation (k b : ℕ) (T : Finset (Fin s)) (m : V → ℕ) :=
  (Fin k × ↥T) ↪ Places b m

abbrev Bases (m : V → ℕ) (s : ℕ) := ∀ i, Block ℂ s (m i)

def place {m : V → ℕ} (W : Bases m s) (p : Places b m) (i : V) (j : Fin b) (x : Fin s) : ℂ :=
  if p.1 = i ∧ p.2.1 = j then W p.1 x p.2.2 else 0

def placed {m : V → ℕ} {T : Finset (Fin s)} (W : Bases m s) (a : Allocation k b T m) :
    Cells V b k s :=
  fun i u => Matrix.of fun x y => if h : y ∈ T then place W (a (u.2,⟨y,h⟩)) i u.1 x else 0

def occupied {m : V → ℕ} {T : Finset (Fin s)} (a : Allocation k b T m) (i : V)
    (j : Fin b) (h : Fin k) : Finset (Fin s) :=
  T.filter fun x => ∃ hx : x ∈ T, (a (h,⟨x,hx⟩)).1 = i ∧ (a (h,⟨x,hx⟩)).2.1 = j

end BoundaryDomains.Bounds.Capacity
