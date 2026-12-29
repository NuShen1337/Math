import Statement.Bounds.Geometry.MetricData

/-! # Coordinates of the two private simplices at each label -/

noncomputable section
namespace BoundaryDomains.Bounds.Simplex

open Matrix Finset
open scoped Classical

variable {p d m n : ℕ} {γ Φ ε : ℝ} {V : Type} [Fintype V]

abbrev Labels (p : ℕ) := Fin p ⊕ Fin p

abbrev Space (d p : ℕ) (V : Type) := Fin d ⊕ ((V × Bool) × Fin p)

def side : Labels p → Bool := Sum.elim (fun _ => true) (fun _ => false)

def vertex : Labels p → Fin p := Sum.elim id id

def displacement (γ : ℝ) (s : Bool) : ℝ :=
  if s then Real.sqrt γ/2 else -(Real.sqrt γ/2)

def coord (i j : Fin p) : ℝ :=
  Real.sqrt (p / (2*((p:ℝ)-1))) * ((if j=i then 1 else 0) - (p:ℝ)⁻¹)

def base (e : Space d p V ≃ Fin n) (u : Block ℝ d 1) : Block ℝ n 1 :=
  Matrix.of fun i _ => Sum.elim (fun j => u j 0) (fun _ => 0) (e.symm i)

def offset (e : Space d p V ≃ Fin n) (a : V × Bool) (i : Fin p) : Block ℝ n 1 :=
  Matrix.of fun x _ => Sum.elim (fun _ => 0)
    (fun y => if y.1=a then coord i y.2 else 0) (e.symm x)

def encode (e : Space d p V ≃ Fin n) (γ : ℝ) (u : V → Block ℝ d 1)
    (a : V) (i : Labels p) : Block ℝ n 1 :=
  displacement γ (side i) • base e (u a) + offset e (a,side i) (vertex i)

end BoundaryDomains.Bounds.Simplex
