import Statement.Inverse.Realization.OrderData
import Statement.Inverse.Interpolation.RateCurve

/-! # The three requirements on each component before disjoint union -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

def loss (n : ℕ) : ℝ := (1/2:ℝ)^n

def NearStrict (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, ∀ F : Coeff,
    Reaches F G.Adj 0 (strict F G.Adj - loss n) (k*2^n)

def UpperWindow (L : Curve) (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ d : ℕ, 0 < d →
    C*L.window d ≤ z → Reaches .complex G.Adj z q (11*d)

def LowerWindow (L : Curve) (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ D : ℕ,
    Reaches .complex G.Adj z q D → ∃ d, 0 < d ∧ D = 11*d ∧ c*L.window d ≤ z

structure Component (L : Curve) (G : SimpleGraph V) (q : ℕ) (u v : ℝ) : Prop where
  rat : strict .rational G.Adj = q-u-v
  analytic : strict .complex G.Adj = q-v
  cap : ∀ᶠ z : ℝ in 𝓝[>] 0, envelope .complex G.Adj z ≤ q
  upper : UpperWindow L G q
  near : NearStrict G

end BoundaryDomains.Joint
