import Theoretical.Inverse.Dimension.TerminalIntersection

/-! # Paying each right-hand compression of a polynomial test once -/

noncomputable section
namespace BoundaryDomains.Simultaneous

open Finset Filter Topology
open scoped Classical ComplexOrder

open Free Program RankRing
variable {R I J V : Type} [Ring R] [StarRing R] (D : Scale R)

theorem fee_cut {P : R} (hp : IsStarProjection P) (s : Finset J) (f : J → R) :
    ∃ Q, IsStarProjection Q ∧ P*Q=Q ∧ (∀ i ∈ s, f i * Q=0) ∧
      D.tr P ≤ D.tr Q + ∑ i ∈ s, D.rk (f i * P) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨P,hp,sq hp,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨Q,hq,he,hf,ht⟩ := ih
    have hl : D.rk (f i*Q) ≤ D.rk (f i*P) := by
      rw [← he,← mul_assoc]
      exact D.rank_right _ _
    obtain ⟨T,hT,hg,hv,hu⟩ := D.constrain hq hl
    refine ⟨T,hT,nest he hg,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hv
      · rw [← hg,← mul_assoc,hf j hj,zero_mul]
    · rw [sum_insert hi]
      linarith

theorem trim_tests [Fintype I] [Fintype J] (l r : J → I)
    (P : I → R) (hp : ∀ i, IsStarProjection (P i)) (M : J → R) :
    ∃ Q : I → R, (∀ i, IsStarProjection (Q i)) ∧ (∀ i, P i*Q i = Q i) ∧
      (∀ j, Q (l j)*M j*Q (r j)=0) ∧
      ∑ i, D.tr (P i) ≤ (∑ i, D.tr (Q i)) + ∑ j, D.rk (P (l j)*M j*P (r j)) := by
  let f (j : J) := P (l j)*M j
  choose Q hq he hf ht using fun i =>
    fee_cut D (hp i) (univ.filter fun j => r j = i) f
  refine ⟨Q,hq,he,?_,?_⟩
  · intro j
    have hj : P (l j)*M j*Q (r j) = 0 := hf (r j) j (by simp)
    exact test_on_pieces (hp _) (hq _) (he _) (sq (hq _)) hj
  · have h := sum_le_sum (s := univ) fun i _ => ht i
    rw [sum_add_distrib] at h
    refine h.trans (add_le_add le_rfl ?_)
    rw [← sum_fiberwise univ r (fun j => D.rk (P (l j)*M j*P (r j)))]
    refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_)
    rw [(mem_filter.mp hj).2]

theorem double_rank [Algebra ℂ R] (A : R) : D.rk (A+A) = D.rk A := by
  have he : A + A = algebraMap ℂ R 2 * A := by rw [map_ofNat]; noncomm_ring
  refine le_antisymm ?_ ?_
  · rw [he]
    exact D.rank_mul _ _
  · have hi : A = algebraMap ℂ R (2:ℂ)⁻¹ * (A+A) := by
      rw [he,← mul_assoc,← map_mul,inv_mul_cancel₀ (by norm_num),map_one,one_mul]
    calc D.rk A = D.rk (algebraMap ℂ R (2:ℂ)⁻¹ * (A+A)) := congrArg D.rk hi
         _ ≤ _ := D.rank_mul _ _

theorem fixed_corner {U : R} (hu : U ∈ unitary R) :
    ∃ P, IsStarProjection P ∧ D.tr P + D.rk (1-U) = 1 ∧
      (1+U)*P=P+P ∧ P*(1+U)=P+P := by
  let P := 1-D.rs (1-U)
  have hp : IsStarProjection P := (D.proj _).one_sub
  have h : (1-U)*P=0 := by unfold P; rw [mul_sub,mul_one,D.fixed,sub_self]
  rw [sub_mul,one_mul,sub_eq_zero] at h
  have hg : star U * P = P := by
    calc star U * P = star U * (U*P) := congrArg _ h
         _ = P := by rw [← mul_assoc,show star U * U = 1 from hu.1,one_mul]
  have hn : P*U=P := by simpa [star_mul,sa hp] using congrArg star hg
  refine ⟨P,hp,?_,by rw [add_mul,one_mul,h.symm],by rw [mul_add,mul_one,hn]⟩
  unfold P Scale.rk
  rw [map_sub,D.unit,sub_add_cancel]

theorem sandwich_fee [Algebra ℂ R] {P Q U V : R} (h : P*(1+U) = P+P) (g : (1+V)*Q = Q+Q) (M : R) :
    D.rk (P*M*Q) ≤ D.rk ((1+U)*M*(1+V)) := by
  let A := (1+U)*M*(1+V)
  have he : P*A*Q = (P*M*Q+P*M*Q)+(P*M*Q+P*M*Q) := by
    unfold A
    rw [← mul_assoc,← mul_assoc,h,mul_assoc _ (1+V) Q,g]
    noncomm_ring
  have hx := (D.rank_right (P*A) Q).trans (D.rank_mul P A)
  rw [he,double_rank,double_rank] at hx
  exact hx

end BoundaryDomains.Simultaneous
