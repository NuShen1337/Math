import Statement.Inverse.Cubic.ChainGraph
import Statement.Foundations.Experiments.Definitions

/-! # The cumulative rank along a segmented path -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {F : Coeff} {z t τ : ℝ} {P Q R A B C T U X Y : Square d}

def mass (L : Table (Site n) d) (k : ℕ) : ℕ :=
  (L (port n)).rank + ∑ j : Fin n with j.val < k,
    ((L (left j)).rank + (L (right j)).rank)

def budget (n : ℕ) (z : ℝ) : ℝ := 6*n*z

def penalty (n : ℕ) : ℝ := 1+24*n

def width (n : ℕ) : ℝ := 1/(4+24*n)

def fillPath (n : ℕ) (P : Square d) : Table (Site n) d :=
  Sum.elim (fun _ => P) (fun _ => 1-P)

end BoundaryDomains.Cubic
