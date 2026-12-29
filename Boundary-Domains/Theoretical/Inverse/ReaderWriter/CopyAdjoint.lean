import Theoretical.Inverse.ReaderWriter.BlockExpansion

/-! # Adjoints and signed graphs in the four-axis representation -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

open scoped Matrix

variable [Algebra ℂ R] [StarModule ℂ R]

theorem lift_star (V : Quad R) (M : Square 4) :
    liftBlock V Mᴴ = star (liftBlock V M) := by
  simp only [liftBlock,Matrix.conjTranspose_apply,star_sum,star_smul,star_mul,star_star]
  rw [sum_comm]

theorem lift_port (V : Quad R) (i j : Answer) (s : Bool) :
    liftBlock V (Reader.graph (axis4 i) (axis4 j) (unit4 j i) s) =
    port (V i * star (V i)) (V j * star (V j)) (V j * star (V i)) s := by
  have hn (M : Square 4) : liftBlock V (-M) = - liftBlock V M := by
    simp [liftBlock]
  cases s <;> simp only [Reader.graph,Reader.flip,port,signed,axis4,Bool.false_eq_true,↓reduceIte,lift_scale,
    lift_add,lift_star,lift_unit,hn]

end BoundaryDomains.Free
