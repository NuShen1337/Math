import Statement.Inverse.Payment.GroupedQuestions
import Theoretical.Inverse.Payment.TrimFamily

/-! # Summing all missing answer ranks without a multiplicity factor -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

theorem Game.answer_total (G : Game n q) (a : Fin n → ℝ) :
    ∑ j, ∑ i ∈ G.answers j, a i = ∑ i, a i :=
  sum_fiberwise univ G.owner a

theorem Game.total_rank (G : Game n q) (D : Scale R) (hp : IsStarProjection P)
    (f : Fin n → R) : ∑ _ : Fin q, D.tr P ≤ ∑ i, D.rk (f i) + G.sums D P f := by
  rw [← G.answer_total (fun i => D.rk (f i)),Game.sums,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← D.rank_proj hp]
  exact (D.rank_diff _ _).trans (add_le_add (D.rank_sum _ _) le_rfl)

theorem Game.hole_charge (G : Game n q) (D : Scale R) (hp : IsStarProjection P)
    (f g : Fin n → R) (x : ℝ) (hl : ∑ i, D.rk (f i) ≤ ∑ i, D.tr (g i) + x) :
    G.holes D P g ≤ x + G.sums D P f := by
  rw [Game.holes,sum_sub_distrib,G.answer_total]
  linarith [G.total_rank D hp f]

theorem Game.disjoint (G : Game n q) : Disjoint G.inner G.cross := by
  refine disjoint_left.mpr (fun a hi ha => G.diff a ha ?_)
  exact (mem_filter.mp hi).2.2

theorem Game.clash_sum (G : Game n q) (D : Scale R) (f : Fin n → R) :
    clashes D f (G.inner ∪ G.cross) = clashes D f G.inner + clashes D f G.cross :=
  sum_union G.disjoint

end BoundaryDomains.Payment
