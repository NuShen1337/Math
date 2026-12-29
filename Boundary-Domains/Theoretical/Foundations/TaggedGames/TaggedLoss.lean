import Theoretical.Foundations.TaggedGames.TaggedMeasurement
import Theoretical.Foundations.TaggedGames.TaggedCopies

/-! # Only the two equal-tag branches contribute to loss -/

noncomputable section
namespace BoundaryDomains.Effective

open Finset Filter Topology
open scoped Classical ComplexOrder

open Saturation Reader Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {m n a b p q d e k : ℕ} {G : Arena m n} {A : Arena a p} {B : Arena b q}
  {t s : ℝ}

def taggedCost (A : Arena a p) (B : Arena b q) (M : Strategy a p d) (N : Strategy b q d) :
    (Fin a ⊕ Fin b) → (Fin a ⊕ Fin b) → ℝ
  | .inl i, .inl j => A.lossAt M i j
  | .inr i, .inr j => B.lossAt N i j
  | _, _ => 0

theorem TaggedTest.cost (T : TaggedTest G A B) (M : Strategy a p d) (N : Strategy b q d)
    (x y : Fin m) : G.lossAt (T.combine M N) x y =
      taggedCost A B M N (T.tag x) (T.tag y) := by
  have hr := T.rule x y
  cases hx : T.tag x <;> cases hy : T.tag y <;> rw [hx,hy] at hr
  · rename_i i j
    exact pad_loss (A := A) T.first_inv M _ (i := i) (l := j)
      (by simp [combine,hx]) (by simp [combine,hy]) hr.1
  · simp [taggedCost,Arena.lossAt,Arena.cost,hr]
  · simp [taggedCost,Arena.lossAt,Arena.cost,hr]
  · rename_i i j
    exact pad_loss (A := B) T.second_inv N _ (i := i) (l := j)
      (by simp [combine,hx]) (by simp [combine,hy]) hr.1

theorem TaggedTest.loss (T : TaggedTest G A B) (M : Strategy a p d) (N : Strategy b q d) :
    G.loss (T.combine M N) = A.loss M / 4 + B.loss N / 4 := by
  simp only [Arena.loss,T.cost]
  rw [branch_average G T.tag (taggedCost A B M N)]
  simp only [Fintype.sum_sum_type,taggedCost,mul_zero,sum_const_zero,add_zero,zero_add,
    T.weightFirst,T.weightSecond,div_mul_eq_mul_div,Finset.sum_div]

theorem TaggedTest.play (T : TaggedTest G A B) (ha : oracularPlay A t)
    (hb : oracularPlay B s) : oracularPlay G (t/4+s/4) := by
  obtain ⟨d,hd,M,hm,hc,hl⟩ := ha
  obtain ⟨e,he,N,hn,hc',hl'⟩ := hb
  have hp := Nat.mul_pos hd he
  obtain ⟨U,hU,hu,ht⟩ := lift_play M hm hc hl hp (dvd_mul_right d e)
  obtain ⟨V,hV,hv,hs⟩ := lift_play N hn hc' hl' hp (dvd_mul_left e d)
  refine ⟨_,hp,T.combine U V,T.measurement hU hV,T.oracular hu hv,?_⟩
  rw [T.loss]
  linarith

end BoundaryDomains.Effective
