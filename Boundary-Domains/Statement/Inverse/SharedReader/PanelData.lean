import Statement.Inverse.SharedReader.EventData

/-! # A shared corner and five additional questions -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

structure Seen (D : Scale R) (δ : ℝ) (K : R) (F : Quad R) : Prop where
  family : Family F
  inside : K * mass F = mass F
  bound : D.tr K ≤ D.tr (mass F) + δ

structure Panel (D : Scale R) (δ : ℝ) (K : R) (g : Board R) : Prop where
  nonneg : 0 ≤ δ
  corner : IsStarProjection K
  rows : ∀ p, Seen D δ K (g p)
  linked : conflict g

end BoundaryDomains.Free
