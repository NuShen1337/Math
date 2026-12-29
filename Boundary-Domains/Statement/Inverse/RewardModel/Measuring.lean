import Statement.Inverse.RewardModel.RewardData

/-! # Preserving a partition while approximating its individual projections -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

def safeGram (P Q : Square d) := 1-P*Q*P

def avoid (P Q : Square d) :=
  let B := (1-Q)*P
  B * (safeGram P Q)⁻¹ * Bᴴ

structure Resolved (s : Finset I) (f : I → Square d) : Prop where
  proj : ∀ i ∈ s, IsProjection (f i)
  apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i*f j=0

structure Measurements (G : Game n q) (f : Fin n → Square d) : Prop where
  proj : ∀ i, IsProjection (f i)
  complete : ∀ j, ∑ i ∈ G.answers j, f i = 1
  within : ∀ a ∈ G.inner, f a.1*f a.2=0

end BoundaryDomains.Payment
