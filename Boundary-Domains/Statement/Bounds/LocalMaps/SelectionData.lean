import Statement.Bounds.LocalMaps.MapData

/-! # A continuous exponential selection rule and the induced predictions -/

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

def gibbs (t : ℝ) (a : E → ℝ) (e : E) :=
  Real.exp (t * a e) / (∑ i, Real.exp (t * a i))

abbrev Belief (V A : Type) := V × A × Word A → ℝ

def forecast (b : Belief V (Grid m k K)) (x : Word (Grid m k K)) (v : V) : Block ℝ m k :=
  Matrix.of fun i j => (∑ z, ((if x (i,j,z) then (1:ℝ) else -1) -
    b (v,(i,j,z),x)) / Real.sqrt K) / Real.sqrt m

def select (l r : E → V) (q : E → Block ℝ k 1) (b : Belief V (Grid m k K))
    (e : E) (x : Word (Grid m k K)) :=
  gibbs ((m:ℝ)*Fintype.card E) (fun a => loss (forecast b x (l a)) (forecast b x (r a)) (q a)) e

def update (l r : E → V) (q : E → Block ℝ k 1) (b : Belief V (Grid m k K)) :
    Belief V (Grid m k K) :=
  fun i => bias (weightsAt l r (select l r q b) i.1) i.2.1 i.2.2

end BoundaryDomains.Bounds.Local
