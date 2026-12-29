import Paper.Inverse.MatrixSlots.TraceImage

/-! # Projection lifts meeting the rational quota even at equality -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

open Tracial

theorem reserved_lift {w : Ultrafilter ℕ} (hw : (w : Filter ℕ) ≤ atTop)
    {P : Product w} (hp : star P=P) (hi : P*P=P) (hk : 0 < k) (hl : l ≤ k)
    (he : (l:ℝ)/k ≤ (tau w P).re) :
    ∃ A : SeqMat, quotient w A = P ∧ ∀ n, IsProjection (A.val n) ∧ l*n ≤ k*(A.val n).rank := by
  obtain ⟨A,rfl,ha⟩ := projection_lift hp hi
  let t := (l:ℝ)/k
  let r (n : ℕ) := max (A.val n).rank (slotHeight t n)
  have hr (n : ℕ) : r n ≤ n := by
    apply max_le
    · have h := Residual.complement_rank (ha n)
      omega
    · exact Nat.sub_le _ _
  choose B hb hm hr' using fun n => enlarge (ha n) (le_max_left _ _) (hr n)
  let C : SeqMat := ⟨B,1,fun n => (hb n).norm_le_one⟩
  refine ⟨C,same_class ha hb hm ?_,fun n => ⟨hb n,?_⟩⟩
  · have hh := reserved_limit hw (representative_limit w ha) (by positivity)
      ((div_le_one (by positivity : (0:ℝ) < k)).mpr (by exact_mod_cast hl)) he
    apply hh.congr
    intro n
    change _ = ((B n).rank:ℝ)/n
    rw [hr',show (r n:ℝ) = max ((A.val n).rank:ℝ) (slotHeight t n:ℝ) by
      simp only [r,Nat.cast_max]]
  · change _ ≤ k*(B n).rank
    rw [hr']
    exact (slot_quota n hk hl).trans (Nat.mul_le_mul_left k (le_max_right _ _))

end BoundaryDomains.RankRing
