import Theoretical.Foundations.FiberWindow.SpanBound

/-! # A full-rank span with the original field of coefficients -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {d n L : ℕ} {z t : ℝ} {F : Coeff} {A B P Q : Square d}

open Saturation

variable {s : Finset V} {M : Table V d}

theorem clique_span (h : Controlled s M z) (hf : ∀ i ∈ s, Entries F (M i))
    (hz : 0 ≤ z) (hs : ((s.card:ℝ)-1)*z < 1) :
    ∃ Q : Square d, IsProjection Q ∧ Entries F Q ∧
      Q.rank = ∑ i ∈ s, (M i).rank ∧ (∀ i ∈ s, Q*M i = M i) ∧
      ∀ (A : Square d) (t : ℝ), 0 ≤ t → (∀ i ∈ s, ‖M i*A‖^2 ≤ t) →
        (1-((s.card:ℝ)-1)*z)*‖Q*A‖^2 ≤ s.card*t := by
  induction s using Finset.induction_on generalizing M z with
  | empty =>
    refine ⟨0,⟨by simp,by simp⟩,Entries.zero _,by simp,by simp,?_⟩
    simp
  | @insert i s hi ih =>
    have hp := h.proj i (mem_insert_self _ _)
    have hc := hf i (mem_insert_self _ _)
    rcases s.eq_empty_or_nonempty with rfl | hn
    · refine ⟨M i,hp,hc,by simp,?_,?_⟩
      · simpa using hp.idem
      intro A t _ ha
      simpa using ha i (mem_insert_self _ _)
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hs
    have hm : 1 ≤ (s.card:ℝ) := by exact_mod_cast card_pos.mpr hn
    obtain ⟨hu,hz',hs'⟩ := wide_step hm hz hs
    obtain ⟨N,hN,hx⟩ := h.reduce hi hz hu
    obtain ⟨Q,hq,he,hr,hq',hb⟩ := ih hN
      (fun j hj => image_entries (hx j hj) hc (hf _ (mem_insert_of_mem hj))) hz' hs'
    have ho : Q*M i = 0 := by
      have hl := hb (M i) 0 le_rfl (fun j hj => by
        rw [norm_reverse (hN.proj j hj) hp,(hx j hj).orth]
        simp)
      rw [mul_zero] at hl
      have hv := nonpos_of_mul_nonpos_right hl (sub_pos.mpr hs')
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Q*M i)])
    have ha := span_add hp hq ho
    refine ⟨M i+Q,ha.1,hc.add he,?_,?_,bound_extension h hi hz hu hs hq ho hx hb⟩
    · rw [ha.2,hr,sum_insert hi]
      exact congrArg _ (sum_congr rfl fun j hj => (hx j hj).ranks)
    · intro j hj
      rw [Matrix.add_mul]
      rcases mem_insert.mp hj with rfl | hj
      · rw [ho,hp.idem,add_zero]
      have hs₁ : Q * ((1-M i)*M j) = (1-M i)*M j := by
        rw [← (hx j hj).action,← Matrix.mul_assoc,hq' _ hj]
      rw [← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,ho,sub_zero,
        Matrix.sub_mul,Matrix.one_mul] at hs₁
      rw [hs₁,add_sub_cancel]

end BoundaryDomains.Flips
