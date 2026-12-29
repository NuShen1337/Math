import Theoretical.Inverse.Payment.RightProduct

/-! # Intersecting kernels at their individual rank costs -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

theorem Closed.all_cuts (hc : Closed D L) (hp : IsStarProjection P) (hP : P ∈ L)
    (s : Finset I) (f : I → R) (hf : ∀ i, f i ∈ L) :
    ∃ Q ∈ L, IsStarProjection Q ∧ P*Q=Q ∧ (∀ i ∈ s, f i*Q=0) ∧
      D.tr P ≤ D.tr Q + ∑ i ∈ s, D.rk (f i*P) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨P,hP,hp,sq hp,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨T,ht,hT,hpt,hv,hl⟩ := ih
    obtain ⟨Q,hq,hQ,htq,he,ha⟩ := hc.cut hT ht (hf i)
    refine ⟨Q,hq,hQ,nest hpt htq,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact he
      · rw [← htq,← mul_assoc,hv j hj,zero_mul]
    · rw [sum_insert hi]
      have hu := D.rank_right (f i*P) T
      rw [mul_assoc,hpt] at hu
      linarith

end BoundaryDomains.Payment
