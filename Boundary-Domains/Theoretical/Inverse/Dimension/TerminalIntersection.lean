import Theoretical.Inverse.Dimension.CutFamily

/-! # Intersections in a fixed corner and the rank charge for repeated occurrences -/

noncomputable section
namespace BoundaryDomains.Free

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R I J V : Type} [Ring R] [StarRing R] {P Q X Y : R} (D : Scale R)

theorem Scale.corner_meet (hp : IsStarProjection P)
    (s : Finset I) (A : I → R) (ha : ∀ i ∈ s, IsStarProjection (A i) ∧ P*A i = A i) :
    ∃ Q, IsStarProjection Q ∧ P*Q = Q ∧ (∀ i ∈ s, A i * Q = Q) ∧
      (∀ T, P*T = T → (∀ i ∈ s, A i * T = T) → Q*T = T) ∧
      D.tr P - D.tr Q ≤ ∑ i ∈ s, (D.tr P - D.tr (A i)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨P,hp,sq hp,by simp,fun _ h _ => h,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨U,hu,hpU,hU,hmax,htr⟩ := ih (fun j hj => ha j (mem_insert_of_mem hj))
    obtain ⟨hx,hx'⟩ := ha i (mem_insert_self _ _)
    let T := D.rs ((P-A i)*U)
    have ht : IsStarProjection T := D.proj _
    have htu : T*U=T := D.rs_le (by rw [mul_assoc,sq hu])
    have hut : U*T=T := by simpa only [star_mul,sa hu,sa ht] using congrArg star htu
    have hpt := nest hpU hut
    have hstep : U*(U-T)=U-T := by rw [mul_sub,sq hu,hut]
    have hr : D.tr T ≤ D.tr P - D.tr (A i) := by
      have h := D.rank_right (P-A i) U
      rw [D.rank_proj (hx.sub_of_mul_eq_right hp hx'),map_sub] at h
      exact h
    refine ⟨U-T,ht.sub_of_mul_eq_right hu hut,nest hpU hstep,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · have h : (P-A j)*U*T=(P-A j)*U := D.fixed _
        rw [mul_assoc,hut,sub_mul,sub_mul,hpU,hpt] at h
        rw [mul_sub]
        apply sub_eq_zero.mp
        rw [← sub_eq_zero] at h
        convert h using 1
        abel
      · exact nest (hU j hj) hstep
    · intro Z hz he
      have hul := hmax Z hz fun j hj => he j (mem_insert_of_mem hj)
      have htZ : T*Z = 0 := D.kills _ _ (by
        rw [mul_assoc,hul,sub_mul,hz,he i (mem_insert_self _ _),sub_self])
      rw [sub_mul,hul,htZ,sub_zero]
    · rw [map_sub,sum_insert hi]
      linarith

theorem Scale.occurrence_charge (hp : IsStarProjection P)
    (s : Finset I) (A : I → R) (ha : ∀ i ∈ s, IsStarProjection (A i) ∧ P*A i = A i) :
    ∃ Q, IsStarProjection Q ∧ P*Q = Q ∧ (∀ i ∈ s, A i * Q = Q) ∧
      (∀ T, P*T = T → (∀ i ∈ s, A i * T = T) → Q*T = T) ∧
      2*(∑ i ∈ s, D.tr (A i)) - (2*(s.card:ℝ)-1)*D.tr P ≤ D.tr Q := by
  obtain ⟨Q,hq,he,hf,hg,ht⟩ := D.corner_meet hp s A ha
  refine ⟨Q,hq,he,hf,hg,?_⟩
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at ht
  linarith [D.le hp hq he]

theorem Scale.identical_charge (P : R) (s : Finset I) :
    2*(∑ _i ∈ s, D.tr P) - (2*(s.card:ℝ)-1)*D.tr P = D.tr P := by
  rw [sum_const,nsmul_eq_mul]
  ring

theorem test_on_pieces (hp : IsStarProjection P) (hx : IsStarProjection X)
    (hx' : P*X=X) (hy' : Q*Y=Y) {M : R} (h : P*M*Q=0) : X*M*Y=0 := by
  calc X*M*Y = X*(P*M*Q)*Y := by
              rw [← mul_assoc,← mul_assoc,flip hp hx hx',mul_assoc _ Q Y,hy']
       _ = 0 := by rw [h,mul_zero,zero_mul]

end BoundaryDomains.Free
