import Paper.Inverse.Separable.CoordinateScale
import Statement.Inverse.Separable.NearData

/-! # A countable family whose trace closure contains every projection trace -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V J I : Type} {w : Ultrafilter ℕ} {d k m n : ℕ}
  {A B C : SeqMat} {x y z : ℝ}

theorem flag_seed (w : Ultrafilter ℕ) (hw : (w:Filter ℕ) ≤ atTop) :
    ∃ A : Set (Product w), A.Countable ∧ ∀ B, A ⊆ B → TraceDense (tau w) B := by
  let P (x : ℝ) := quotient w (flag x)
  refine ⟨Set.range (fun q : ℚ => P q),Set.countable_range _,fun B hb x hx hu => ?_⟩
  obtain ⟨ha,hi⟩ := projection_image (P:=flag x) w (flag_range x)
  refine ⟨P x,?_,ha,hi,flag_trace hw hx hu⟩
  intro ε he
  obtain ⟨q,hq,hq',hq''⟩ : ∃ q : ℚ, (0:ℝ) ≤ q ∧ (q:ℝ) ≤ x ∧ x-(q:ℝ) < ε^2 := by
    rcases hx.eq_or_lt with rfl|hp
    · exact ⟨0,by simp,by simp,by simp [sq_pos_of_pos he]⟩
    obtain ⟨q,hr,hs⟩ := exists_rat_btwn (max_lt hp (show x-ε^2 < x by nlinarith))
    exact ⟨q,((max_lt_iff.mp hr).1).le,hs.le,by linarith [(max_lt_iff.mp hr).2]⟩
  refine ⟨P q,hb ⟨q,rfl⟩,?_⟩
  unfold P
  rw [lengthTwo,flag_gap hw hq hq' hu]
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr hq')]

end BoundaryDomains.Tracial
