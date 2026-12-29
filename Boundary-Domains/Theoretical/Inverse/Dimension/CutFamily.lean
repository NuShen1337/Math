import Theoretical.Inverse.Dimension.CutKernel

/-! # Simultaneous intersections with a finite family of kernels -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

variable (D : Scale R)

theorem Scale.constrain_all (hp : IsStarProjection P) (s : Finset I) (f : I → R)
    (h : ∀ i ∈ s, D.rk (f i * P) ≤ x) :
    ∃ Q, IsStarProjection Q ∧ P*Q=Q ∧ (∀ i ∈ s, f i * Q=0) ∧
      D.tr P ≤ D.tr Q + s.card * x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨P,hp,sq hp,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨Q,hq,he,hf,ht⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    have hl : D.rk (f i*Q) ≤ x := by
      rw [← he,← mul_assoc]
      exact (D.rank_right _ _).trans (h i (mem_insert_self _ _))
    obtain ⟨T,hT,hg,hv,hu⟩ := D.constrain hq hl
    refine ⟨T,hT,nest he hg,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hv
      · rw [← hg,← mul_assoc,hf j hj,zero_mul]
    · rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      linarith

end BoundaryDomains.Free
