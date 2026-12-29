import Theoretical.Inverse.Dimension.OrthogonalSum

/-! # Splitting a projection against the common target -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

theorem Scale.trim (D : Scale R) (hp : IsStarProjection P) (hq : IsStarProjection Q) :
    ∃ A B, IsStarProjection A ∧ IsStarProjection B ∧ P*A=A ∧
      D.tr A = min (D.tr P) (D.tr Q) ∧ D.tr B = D.tr Q-D.tr A := by
  rcases le_total (D.tr P) (D.tr Q) with h|h
  · obtain ⟨X,hx,he,ht,_⟩ := D.take hp hq h
    exact ⟨P,Q-X,hp,hx.sub_of_mul_eq_right hq he,sq hp,(min_eq_left h).symm,
      by rw [map_sub,ht]⟩
  · obtain ⟨X,hx,he,ht,_⟩ := D.take hq hp h
    exact ⟨X,0,hx,.zero _,he,ht.trans (min_eq_right h).symm,by rw [map_zero,ht,sub_self]⟩

theorem Scale.below (D : Scale R) (s : Finset I) (F : I → R)
    (hf : ∀ i, IsStarProjection (F i)) (hp : IsStarProjection P)
    (hh : ∑ i ∈ s, D.tr (F i) ≤ D.tr P) :
    ∃ G : I → R, (∀ i ∈ s, IsStarProjection (G i) ∧ P*G i=G i ∧ D.tr (G i)=D.tr (F i)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → G i*G j=0 := by
  induction s using Finset.induction_on generalizing P with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at hh
    have hl := sum_nonneg (s:=s) fun j _ => D.pos _ (hf j)
    obtain ⟨A,ha,he,ht,_⟩ := D.take (hf i) hp (by linarith)
    have hk := ha.sub_of_mul_eq_right hp he
    obtain ⟨G,hg,hd⟩ := ih hk (by rw [map_sub,ht]; linarith)
    have hx : ∀ j ∈ s, A*G j=0 := by
      intro j hj
      exact kill (sq ha) (hg j hj).2.1 (by rw [mul_sub,flip hp ha he,sq ha,sub_self])
    refine ⟨Function.update G i A,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [Function.update_self]
        exact ⟨ha,he,ht⟩
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact ⟨(hg j hj).1,nest (show P*(P-A)=P-A by rw [mul_sub,sq hp,he]) (hg j hj).2.1,
          (hg j hj).2.2⟩
    · intro j hj l hl' hjl
      rcases mem_insert.mp hj with rfl|hj0 <;> rcases mem_insert.mp hl' with rfl|hl0
      · exact (hjl rfl).elim
      · rw [Function.update_self,Function.update_of_ne hjl.symm]
        exact hx _ hl0
      · rw [Function.update_self,Function.update_of_ne hjl]
        exact rev ha (hg _ hj0).1 (hx _ hj0)
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj0 hi),
          Function.update_of_ne (ne_of_mem_of_not_mem hl0 hi)]
        exact hd _ hj0 _ hl0 hjl

end BoundaryDomains.Free
