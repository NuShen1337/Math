import Statement.Bounds.Binary.TreeData

/-! # Replicated conditional signs and simultaneous loss -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {V E : Type} [Fintype E] {l r j : E → V}
  {q : Block ℝ k 1} {W : E → Weight A}

abbrev Grid (m k K : ℕ) := Fin m × Fin k × Fin K

def coefficient (q : Block ℝ k 1) (a : Grid m k K) := q a.2.1 0 / Real.sqrt K

def sample (w : Weight (Grid m k K)) (x : Word (Grid m k K)) : Block ℝ m k :=
  Matrix.of fun i j => (∑ z, signal w (i,j,z) x / Real.sqrt K) / Real.sqrt m

def len (M : Block ℝ m k) := Real.sqrt (energy M)

def loss (M N : Block ℝ m k) (q : Block ℝ k 1) :=
  energy (M-N) + (len (M*q)-1)^2 + (len (N*q)-1)^2

def incidence (l r : E → V) (v : V) := univ.filter fun e => l e = v ∨ r e = v

def weightsAt (l r : E → V) (W : E → Weight A) (v : V) (x : Word A) :=
  if (incidence l r v).Nonempty then ∑ e ∈ incidence l r v, W e x else 1

def degreeLimit (l r : E → V) (Δ : ℕ) : Prop :=
  (∀ v, (univ.filter fun e => l e = v).card ≤ Δ) ∧
    ∀ v, (univ.filter fun e => r e = v).card ≤ Δ

end BoundaryDomains.Bounds.Local
