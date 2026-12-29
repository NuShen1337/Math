import Statement.Bounds.Binary.TreeData

/-! # Weighted rows and the quadratic error of a partial sample -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}

def running (r : A → Fin m) (c : A → ℝ) (w : Weight A) (S : Finset A)
    (x : Word A) (i : Fin m) :=
  ∑ a ∈ S, (if r a = i then c a else 0)*signal w a x

def prior (r : A → Fin m) (c : A → ℝ) (w : Weight A) (a : A) (x : Word A) :=
  running r c w (past a) x (r a)

def slope (r : A → Fin m) (c : A → ℝ) (w : Weight A) (a : A) (x : Word A) :=
  2*c a*(prior r c w a x-c a*bias w a x)

def penalty (c : A → ℝ) (w : Weight A) (x : Word A) :=
  ∑ a, (c a)^2*(bias w a x)^2

def fluctuation (r : A → Fin m) (c : A → ℝ) (w : Weight A) (x : Word A) :=
  ∑ a, slope r c w a x*signal w a x

def normalized (r : A → Fin m) (c : A → ℝ) : Prop :=
  ∀ i, (∑ a, (if r a = i then c a else 0)^2) = 1

end BoundaryDomains.Bounds.Local
