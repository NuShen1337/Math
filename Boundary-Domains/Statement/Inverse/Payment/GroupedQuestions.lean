import Statement.Inverse.Payment.PayData

/-! # Questions, disjoint answer labels and the two sets of forbidden pairs -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

structure Game (n q : ℕ) where
  owner : Fin n → Fin q
  cross : Finset (Fin n × Fin n)
  diff : ∀ a ∈ cross, owner a.1 ≠ owner a.2

def Game.inner (G : Game n q) :=
  univ.filter (fun a : Fin n × Fin n => a.1 < a.2 ∧ G.owner a.1 = G.owner a.2)

def Game.answers (G : Game n q) (j : Fin q) :=
  univ.filter (fun i => G.owner i = j)

def Game.sums (G : Game n q) (D : Scale R) (P : R) (f : Fin n → R) :=
  ∑ j, D.rk (P - ∑ i ∈ G.answers j, f i)

def Game.holes (G : Game n q) (D : Scale R) (P : R) (g : Fin n → R) :=
  ∑ j, (D.tr P - ∑ i ∈ G.answers j, D.tr (g i))

def Game.loss (G : Game n q) (D : Scale R) (P : R) (g : Fin n → R) :=
  G.holes D P g + ∑ a ∈ G.cross, D.tr (g a.1 * g a.2)

def Game.localCost (G : Game n q) (D : Scale R) (P : R) (f : Fin n → R) :=
  defects D f + G.sums D P f + clashes D f G.inner

def Game.hardCost (G : Game n q) (D : Scale R) (P Z : R) (f : Fin n → R) :=
  shifts D P Z n + G.localCost D P f + clashes D f G.cross

structure Partial (G : Game n q) (P : R) (g : Fin n → R) : Prop where
  proj : ∀ i, IsStarProjection (g i)
  inside : ∀ i, P*g i=g i
  apart : ∀ a ∈ G.inner, g a.1*g a.2=0

def Game.sound (G : Game n q) (D : Scale R) : Prop :=
  ∀ (P : R) (g : Fin n → R), IsStarProjection P → Partial G P g →
    D.tr P/2 ≤ G.loss D P g

end BoundaryDomains.Payment
