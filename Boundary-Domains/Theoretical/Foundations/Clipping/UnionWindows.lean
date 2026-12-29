import Theoretical.Foundations.Clipping.BinaryValues

/-! # Disjoint union commutes with suprema over orders and infima over windows -/

noncomputable section
namespace BoundaryDomains.Clip

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {F : Coeff}
variable {k m n d s B : ℕ} {z t : ℝ}

variable [Fintype V] [Fintype W]

theorem optimum_le_envelope (F : Coeff) (G : SimpleGraph V) (hd : 0 < d) (hz : 0 ≤ z) :
    optimum F G.Adj d z ≤ envelope F G.Adj z := by
  obtain ⟨P,hp,he⟩ := optimum_attained F G.Adj d hz
  exact he.ge.trans (hp.le_envelope hd)

theorem envelope_add (F : Coeff) (G : SimpleGraph V) (H : SimpleGraph W) (hz : 0 ≤ z) :
    envelope F (G ⊕g H).Adj z = envelope F G.Adj z + envelope F H.Adj z := by
  apply le_antisymm
  · apply envelope_le hz
    intro d hd P hp
    rw [split_score]
    exact add_le_add ((split_fits hp).1.le_envelope hd) ((split_fits hp).2.le_envelope hd)
  · rw [← le_sub_iff_add_le]
    apply envelope_le hz
    intro d hd P hp
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply envelope_le hz
    intro n hn Q hq
    have h := optimum_le_envelope F (G ⊕g H) (Nat.mul_pos hd hn) hz
    rw [optimum_add _ _ _ _ hz] at h
    rw [le_sub_iff_add_le,add_comm]
    exact le_trans (add_le_add
      (hp.le_optimum.trans (optimum_multiple _ _ hz hd (Nat.mul_pos hd hn) (dvd_mul_right _ _)))
      (hq.le_optimum.trans (optimum_multiple _ _ hz hn (Nat.mul_pos hd hn) (dvd_mul_left _ _)))) h

theorem strict_add (F : Coeff) (G : SimpleGraph V) (H : SimpleGraph W) :
    strict F (G ⊕g H).Adj = strict F G.Adj + strict F H.Adj :=
  envelope_add F G H le_rfl

theorem soft_add (F : Coeff) (G : SimpleGraph V) (H : SimpleGraph W) :
    soft F (G ⊕g H).Adj = soft F G.Adj + soft F H.Adj := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    apply le_soft
    intro u hu
    rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
    apply le_soft
    intro v hv
    rw [sub_le_iff_le_add,add_comm]
    have hm := lt_min hu hv
    apply (soft_le_envelope _ _ hm).trans
    rw [envelope_add _ _ _ hm.le]
    exact add_le_add (envelope_mono _ _ hm.le (min_le_left _ _))
      (envelope_mono _ _ hm.le (min_le_right _ _))
  · apply le_soft
    intro w hw
    rw [envelope_add _ _ _ hw.le]
    exact add_le_add (soft_le_envelope _ _ hw) (soft_le_envelope _ _ hw)

end BoundaryDomains.Clip
