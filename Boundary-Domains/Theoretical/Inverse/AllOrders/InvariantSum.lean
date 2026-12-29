import Statement.Inverse.AllOrders.ResidueData

/-! # The sum of residues detects a proper translation-invariant set -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology Real RootTable Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n a B k d : ℕ} {D : Set ℕ} {t : ℝ}

theorem translation_sum (S : Finset (ZMod a)) (d : ℕ)
    (h : ∀ x ∈ S, x + d ∈ S) : addOrderOf (S.card : ZMod a) ∣ d := by
  let f : ZMod a → ZMod a := fun x => x+d
  have hi : Function.Injective f := fun _ _ he => add_right_cancel he
  have hs : S.image f ⊆ S := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact h x hx
  have he : S.image f = S := eq_of_subset_of_card_le hs (card_image_of_injective S hi).ge
  have hh := sum_image (f := fun x : ZMod a => x) (s:=S) hi.injOn
  rw [he] at hh
  simp only [f,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul,mul_comm]
  exact add_left_cancel ((add_zero _).trans hh).symm

theorem full_by_translation [NeZero a] (S : Finset (ZMod a)) (hS : S.Nonempty)
    (h : ∀ l : ℕ, l.Prime → ∃ d : ℕ, (¬ l ∣ d) ∧ ∀ x ∈ S, x+d ∈ S) :
    S = univ := by
  have ho : addOrderOf (S.card : ZMod a) = 1 := by
    by_contra hn
    obtain ⟨l,hl,hd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨d,hh,he⟩ := h l hl
    exact hh (hd.trans (translation_sum S d he))
  have hc := addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf (S.card : ZMod a) ∣ 1 by rw [ho])
  rw [one_smul,ZMod.natCast_eq_zero_iff] at hc
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ,ZMod.card]
  exact Nat.le_of_dvd (card_pos.mpr hS) hc

end BoundaryDomains.Phase
