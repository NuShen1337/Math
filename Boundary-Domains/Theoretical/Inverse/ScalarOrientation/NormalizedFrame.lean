import Statement.Inverse.ScalarOrientation.FrameChoice
import Theoretical.Inverse.ScalarOrientation.LiftSign
import Theoretical.Foundations.Reader.AxisBases

/-! # An exact coordinate corner and a single orientation on the ultrafilter -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}

theorem larger_frame {P : D.Rows} (hp : ∀ i, IsProjection (P i)) :
    ∃ F : FrameChoice D, D.reduce F.projection = D.reduce P ∨
      D.reduce F.projection = 1 - D.reduce P := by
  let Large (i : D.index) := D.ord i ≤ 2 * (P i).rank
  let Q : D.Rows := fun i => if Large i then P i else 1-P i
  have hq (i : D.index) : IsProjection (Q i) := by
    dsimp only [Q]
    split
    · exact hp i
    · exact Residual.complement (hp i)
  have hsize (i : D.index) : D.ord i ≤ 2 * (Q i).rank := by
    dsimp only [Q,Large]
    have := Residual.complement_rank (hp i)
    split <;> omega
  choose U hu hu' using fun i => Reader.axis_basis (hq i) rfl
  let F : FrameChoice D := ⟨fun i => (Q i).rank,fun i =>
    by simpa using (Q i).rank_le_card_width,hsize,U,hu⟩
  have hF : F.projection = Q := funext hu'
  refine ⟨F,?_⟩
  rw [hF]
  rcases D.ω.em Large with h|h
  · left
    exact reduce_eventual (h.mono fun i hi => ite_eq_left hi)
  · right
    rw [← map_one D.reduce,← map_sub]
    exact reduce_eventual (h.mono fun i hi => ite_eq_right hi)

theorem FrameChoice.read_null (F : FrameChoice D) {A : D.Rows} (ha : D.null A) :
    F.target.null (F.read A) := by
  unfold Tower.null at *
  have h := ha.const_mul 2
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => by positivity) ?_
  intro i
  have hp : (0:ℝ) < F.target.ord i := by exact_mod_cast F.target.pos i
  have hp' : (0:ℝ) < D.ord i := by exact_mod_cast D.pos i
  have hd : (D.ord i:ℝ) ≤ 2 * F.target.ord i := by
    exact_mod_cast (show D.ord i ≤ 2 * F.target.ord i from F.twice i)
  have hr : ((F.read A i).rank:ℝ) ≤ (A i).rank :=
    Nat.cast_le.mpr ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  dsimp only
  rw [← mul_div_assoc,div_le_div_iff₀ hp hp']
  exact (mul_le_mul hr hd hp'.le (by positivity)).trans_eq (by ring)

theorem FrameChoice.read_eq (F : FrameChoice D) {A B : D.Rows}
    (h : D.reduce A = D.reduce B) : F.target.reduce (F.read A) = F.target.reduce (F.read B) := by
  have hs : F.read (A-B) = F.read A - F.read B := by
    funext i
    simp only [FrameChoice.read,Pi.sub_apply,Matrix.mul_sub,Matrix.sub_mul]
  rw [reduce_eq,← hs]
  exact F.read_null ((reduce_eq _ _ _).mp h)

end BoundaryDomains.RankRing
