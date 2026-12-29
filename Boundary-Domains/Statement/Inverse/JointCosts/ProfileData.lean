import Statement.Inverse.Realization.JointData

/-! # The infimum window, exact order bounds and the exponent of the eventual period -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

def threshold (F : Coeff) (G : SimpleGraph V) (q D : ℕ) : ℝ :=
  sInf {z : ℝ | 0 ≤ z ∧ (q:ℝ) ≤ optimum F G.Adj D z}

structure ProfileLaw (L : Curve) (G : SimpleGraph V) (q : ℕ) (c C : ℝ) : Prop where
  lower_pos : 0 < c
  upper_pos : 0 < C
  lower : ∀ {F : Coeff} {D : ℕ} {z : ℝ}, 0 ≤ z → Reaches F G.Adj z q D →
    c * L.profile D ≤ z
  upper : ∀ (F : Coeff) (D : ℕ), 0 < D → Reaches F G.Adj (C*L.profile D) q D

def LeastPeriod (f : ℕ → ℕ) (g : ℕ) : Prop :=
  0 < g ∧ TailPeriod f g ∧ ∀ p, TailPeriod f p → g ∣ p

def periodExponent (α : ℝ) := α/(1+α)

end BoundaryDomains.Joint
