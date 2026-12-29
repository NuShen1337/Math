import Statement.Inverse.RewardModel.RewardData

/-! # A quadratic certificate for a small cross product -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

def errorPair (t : ℝ) (P C R : Square d) :=
  Cᴴ*C + Rᴴ*R - ((t:ℂ)^2) • P

def Game.softCost (G : Game n q) (D : Scale (Square d)) (t : ℝ) (P : Square d)
    (f : Fin n → Square d) (C : Fin n × Fin n → Square d) :=
  G.localCost D P f +
    ∑ a ∈ G.cross, D.rk (errorPair t P (C a) (f a.1 * f a.2))

def Game.len (G : Game n q) := n + G.cross.card + G.cross.card

def tau (n : ℕ) : ℚ := 1 / 2^(n+2)

end BoundaryDomains.Payment
