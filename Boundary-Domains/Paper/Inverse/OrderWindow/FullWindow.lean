import Paper.Inverse.OrderWindow.UpperProfile
import Paper.Inverse.OrderWindow.LowerProfile
import Statement.Inverse.JointCosts.ProfileData
import Theoretical.Foundations.Tables.Edge

/-! # Extending the comparison from small windows to every order -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem upper_profile (h : UpperWindow L G q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Coeff) (D : ℕ), 0 < D → Reaches F G.Adj (C*L.profile D) q D := by
  obtain ⟨b,hb,he⟩ := dense_upper h
  obtain ⟨s,hs,hb'⟩ := positive_interval he
  have ht : (q:ℝ) ≤ Fintype.card V := by
    obtain ⟨i,hi⟩ := ((window_limit L).eventually
      (ge_mem_nhds (div_pos hs hb))).exists
    have hh : b*L.profile (11*2^i) ≤ s := by
      rw [profile_multiple]
      exact (le_div_iff₀' hb).mp hi
    obtain ⟨_,P,_,hp⟩ := hb' s hs le_rfl _ (by positivity) hh .complex
    exact hp.trans (score_le P)
  let C := max b (b/s)
  have hc : 0 < C := hb.trans_le (le_max_left _ _)
  refine ⟨C,hc,fun F D hd => ?_⟩
  have hp := (profile_interval L hd).1
  have hz := mul_pos hc hp
  by_cases hx : b*L.profile D ≤ s
  · exact widen (hb' _ (mul_pos hb hp) hx _ hd le_rfl F)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
  have hh : 1 ≤ C*L.profile D := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right b (b/s)) hp.le)
    rw [div_mul_eq_mul_div,one_le_div hs]
    exact (lt_of_not_ge hx).le
  apply (reaches_iff hd hz.le).mpr
  rw [all_one F _ hd hh]
  exact ht

theorem profile_law (h : UpperWindow L G q) (g : LowerWindow L G q) :
    ∃ c C : ℝ, ProfileLaw L G q c C := by
  obtain ⟨C,hC,he⟩ := upper_profile h
  obtain ⟨c,hc,hf⟩ := lower_profile g
  exact ⟨c,C,hc,hC,hf,he⟩

end BoundaryDomains.Joint
