import Statement.Bounds.Geometry.Definitions
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Finite weighted bit strings and successive conditional laws -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}

abbrev Word (A : Type) := A → Bool
abbrev Weight (A : Type) := Word A → ℝ

def idx (a : A) := (Fintype.equivFin A a).val

def past (a : A) : Finset A := univ.filter fun b => idx b < idx a

def agree (S : Finset A) (x y : Word A) : Prop := ∀ i ∈ S, x i = y i

def cell (S : Finset A) (x : Word A) : Finset (Word A) :=
  univ.filter fun y => agree S x y

def size (w : Weight A) (S : Finset A) (x : Word A) := ∑ y ∈ cell S x, w y

def side (a : A) (x : Word A) (i : Bool) : Finset (Word A) :=
  (cell (past a) x).filter fun y => y a = i

def share (w : Weight A) (a : A) (x : Word A) (i : Bool) :=
  (∑ y ∈ side a x i, w y) / size w (past a) x

def bias (w : Weight A) (a : A) (x : Word A) := 2*share w a x true - 1

def signal (w : Weight A) (a : A) (x : Word A) :=
  (if x a then 1 else -1) - bias w a x

def known (S : Finset A) (f : Word A → ℝ) : Prop :=
  ∀ x y, agree S x y → f x = f y

def average (w : Weight A) (S : Finset A) (f : Word A → ℝ) (x : Word A) :=
  (∑ y ∈ cell S x, w y*f y) / size w S x

def moment (w : Weight A) (f : Word A → ℝ) := ∑ x, w x*f x

def mass (w : Weight A) := ∑ x, w x

def surprise (w p : Weight A) (S : Finset A) (x : Word A) :=
  Real.log (size w S x / size p S x)

def excess (w p : Weight A) :=
  moment w (fun x => Real.log (w x/p x)) - mass w * Real.log (mass w/mass p)

end BoundaryDomains.Bounds.Local
