import Statement.Bounds.Binary.TreeData
import Mathlib.Data.ZMod.Basic

/-! # One allowed denominator prime and congruence at an arbitrary modulus -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

abbrev Mat (s : ℕ) := Matrix (Fin s) (Fin s) ℝ

def localAt (p : ℕ) (z : ℝ) : Prop :=
  ∃ (k : ℕ) (a : ℤ), z * (p:ℝ)^k = a

def multiple (p m : ℕ) (z : ℝ) : Prop :=
  ∃ r : ℝ, localAt p r ∧ z = m*r

def rationalAt (p : ℕ) (A : Mat s) : Prop := ∀ i j, localAt p (A i j)

def vanishes (p m : ℕ) (A : Mat s) : Prop := ∀ i j, multiple p m (A i j)

def rotation (A : Mat s) : Prop := Aᵀ*A = 1 ∧ A.det = 1

def level (p m s : ℕ) : Set (Mat s) :=
  {A | rotation A ∧ rationalAt p A ∧ vanishes p m (A-1)}

end BoundaryDomains.Bounds.Congruence
