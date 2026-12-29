import Statement.Inverse.Dimension.FactorDimensionData
import Theoretical.Inverse.Dimension.CornerRules

/-! # Restriction of the amplified operations to one copy -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

open Matrix RankRing

omit [Ring R] [StarRing R] in
theorem single_injective : Function.Injective (singleBlock (R:=R)) :=
  fun _ _ h => congrArg (fun M => M () ()) h

omit [Ring R] [StarRing R] in
theorem as_block (X : Matrix Unit Unit R) : X=singleBlock (X () ()) := by
  ext i j
  cases i
  cases j
  rfl

omit [StarRing R] in
theorem single_zero : singleBlock (0:R) = 0 :=
  rfl

theorem single_adj (X : R) : (singleBlock X)ᴴ = singleBlock (star X) :=
  rfl

omit [StarRing R] in
theorem single_mul (X Y : R) : singleBlock X * singleBlock Y = singleBlock (X*Y) := by
  ext i j
  simp [singleBlock,Matrix.mul_apply]

theorem single_proj : Proj (singleBlock X) ↔ IsStarProjection X := by
  rw [Proj,single_adj,single_mul,single_injective.eq_iff,single_injective.eq_iff,
    isStarProjection_iff',and_comm]

omit [Ring R] [StarRing R] in
theorem single_trace (τ : R → ℂ) (X : R) : mtrace τ (singleBlock X) = (τ X).re := by
  simp [mtrace,singleBlock]

end BoundaryDomains.Free
