import Statement.Inverse.Dimension.RankData

/-! # Rank charges for a list of labels and an oriented set of forbidden pairs -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

def defects [Fintype I] (D : Scale R) (f : I → R) :=
  ∑ i, D.rk (f i - f i*f i)

def clashes (D : Scale R) (f : I → R) (e : Finset (I × I)) :=
  ∑ i ∈ e, D.rk (f i.1 * f i.2)

def shifts (D : Scale R) (P Z : R) (n : ℕ) :=
  ∑ j ∈ (range n).erase 0, D.rk (P*Z^j*P)

def probe (P Z W : R) (j : ℕ) := P * (star (Z^j) * W * Z^j) * P

def posted (Z : R) (f : Fin n → R) := ∑ i, Z^i.val * f i * star (Z^i.val)

structure Closed (D : Scale R) (L : Subring R) : Prop where
  supports : ∀ A ∈ L, D.rs A ∈ L

structure Cells (P : R) (f : I → R) : Prop where
  fixed : ∀ i, P*f i = f i
  adjoint : ∀ i, star (f i) = f i

end BoundaryDomains.Payment
