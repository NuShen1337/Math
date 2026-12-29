import Theoretical.Inverse.TraceScale.OrderedDiagonal

/-! # A monotone family indexed by real cut points -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V J I : Type} {w : Ultrafilter ℕ} {d k m n : ℕ}
  {A B C : SeqMat} {x y z : ℝ}

open RankRing

def flag (x : ℝ) : SeqMat :=
  ⟨fun n => zone ℂ n ⌊x*n⌋₊,1,fun _ => (initial_projector _ _).norm_le_one⟩

theorem flag_range (x : ℝ) (n : ℕ) : IsProjection ((flag x).val n) := by
  exact initial_projector _ _

theorem flag_rank (hx : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    ((flag x).val n).rank = ⌊x*n⌋₊ := by
  apply initial_rank
  apply Nat.cast_le (α:=ℝ) |>.mp
  exact (Nat.floor_le (mul_nonneg hx (Nat.cast_nonneg n))).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg n) hu)

theorem flag_mul (h : y ≤ x) : flag x * flag y = flag y := by
  apply Subtype.ext
  funext n
  exact initial_product _ (Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)))

end BoundaryDomains.Tracial
