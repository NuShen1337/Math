import Statement.Inverse.SharedReader.OutputData

/-! # Matrix units for a reader with four equally sized axes -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

def index4 : Answer ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)

def unit4 (i j : Answer) : Square 4 := Matrix.single (index4 i) (index4 j) 1

def axis4 (i : Answer) := unit4 i i

def liftBlock [Algebra ℂ R] (V : Quad R) (M : Square 4) : R :=
  ∑ i, ∑ j, M (index4 i) (index4 j) • (V i * star (V j))

structure Four (P : R) (V : Quad R) : Prop where
  gram : ∀ i j, star (V i) * V j = if i=j then P else 0
  right : ∀ i, V i * P = V i

end BoundaryDomains.Free
