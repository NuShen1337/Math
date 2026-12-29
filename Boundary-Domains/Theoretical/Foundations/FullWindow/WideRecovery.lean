import Theoretical.Foundations.FullWindow.RecoveryRadius

/-! # Orthogonalizing one row throughout the open clique window -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I : Type} {d m n b : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D P Q : Square d}

variable {s : Finset I} {U V : Table I d}

theorem Controlled.wide_recover (h : Controlled s U z) (hz : 0 ≤ z)
    (hs : ((s.card:ℝ)-1)*z < 1) :
    ∃ V : Table I d, Recovery s U V ((2*((s.card:ℝ)-1)^2-((s.card:ℝ)-1))*z^2) := by
  induction s using Finset.induction_on generalizing U z with
  | empty => exact ⟨U,⟨by simp,by simp,by simp,by simp,by simp⟩⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hs ⊢
    rcases s.eq_empty_or_nonempty with rfl | hn
    · refine ⟨U,⟨h.proj,?_,fun _ _ => rfl,?_,fun _ ha => ha⟩⟩
      · simp
      · intro j hj
        rw [Matrix.sub_mul,Matrix.one_mul,(h.proj j hj).idem,sub_self,norm_zero]
        simp
    have hu : 1 ≤ (s.card:ℝ) := by exact_mod_cast card_pos.mpr hn
    obtain ⟨ht,hz',hs'⟩ := wide_step hu hz hs
    obtain ⟨V,hv,hx⟩ := h.reduce hi hz ht
    obtain ⟨W,hw⟩ := ih hv hz' hs'
    have he : 0 ≤ 2*((s.card:ℝ)-1)^2-((s.card:ℝ)-1) := by
      by_cases h₁ : s.card = 1
      · simp [h₁]
      · have h₂ : 2 ≤ (s.card:ℝ) := by
          have h₃ := card_pos.mpr hn
          exact_mod_cast (show 2 ≤ s.card by omega)
        nlinarith
    obtain ⟨R,hr⟩ := hw.prepend h hx hi (mul_nonneg he (sq_nonneg _))
    exact ⟨R,hr.increase (quadratic_step hu hz hs)⟩

theorem Controlled.wide_repair (h : Controlled s U z) (hz : 0 ≤ z)
    (hs : s.card ≤ b) (hu : ((b:ℝ)-1)*z < 1) :
    ∃ V : Table I d, Recovery s U V (2*(((b:ℝ)-1)*z)^2) := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · exact ⟨U,⟨by simp,by simp,by simp,by simp,by simp⟩⟩
  have h₁ : 1 ≤ (s.card:ℝ) := by exact_mod_cast card_pos.mpr hn
  have ht : (s.card:ℝ) - 1 ≤ (b:ℝ) - 1 := by gcongr
  obtain ⟨V,hv⟩ := h.wide_recover hz ((mul_le_mul_of_nonneg_right ht hz).trans_lt hu)
  refine ⟨V,hv.increase ?_⟩
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

end BoundaryDomains.Saturation
