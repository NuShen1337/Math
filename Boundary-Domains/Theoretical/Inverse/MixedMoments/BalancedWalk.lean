import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # A bounded cyclic primitive for a finite real list of sum zero -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Finset

variable {I : Type} {f : I → ℝ} {B : ℝ}

theorem choose_next (hf : ∀ i, |f i| ≤ B) (s : Finset I) (hne : s.Nonempty)
    (hs : |∑ i ∈ s, f i| ≤ B) : ∃ i ∈ s, |∑ j ∈ s.erase i, f j| ≤ B := by
  have hm : ∃ i ∈ s, |(∑ j ∈ s, f j) - f i| ≤ B := by
    rcases lt_trichotomy (∑ j ∈ s, f j) 0 with h|h|h
    · obtain ⟨i,hi,hn⟩ : ∃ i ∈ s, f i < 0 := by
        by_contra! hc
        exact h.not_ge (sum_nonneg hc)
      refine ⟨i,hi,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith [abs_le.mp hs,abs_le.mp (hf i)]
    · obtain ⟨i,hi⟩ := hne
      exact ⟨i,hi,by simpa only [h,zero_sub,abs_neg] using hf i⟩
    · obtain ⟨i,hi,hn⟩ : ∃ i ∈ s, 0 < f i := by
        by_contra! hc
        exact h.not_ge (sum_nonpos hc)
      refine ⟨i,hi,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith [abs_le.mp hs,abs_le.mp (hf i)]
  obtain ⟨i,hi,h⟩ := hm
  exact ⟨i,hi,by rw [sum_erase_eq_sub hi]; exact h⟩

theorem walk (hf : ∀ i, |f i| ≤ B) (s : Finset I)
    (hs : |∑ j ∈ s, f j| ≤ B) (z : I) (hz : z ∉ s) :
    ∃ (σ : Equiv.Perm I) (g : I → ℝ),
      (∀ j, |g j| ≤ B) ∧ (∀ j ∉ s, g j = 0) ∧
      (∀ j ∉ s, j ≠ z → σ j = j) ∧ g (σ z) = -∑ j ∈ s, f j ∧
      ∀ j ∈ s, g (σ j) = g j + f j := by
  induction s using Finset.strongInductionOn generalizing z with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · have hB := (abs_nonneg _).trans (hf z)
      exact ⟨Equiv.refl I,fun _ => 0,by simp [hB]⟩
    obtain ⟨i,hi,ht⟩ := choose_next hf s hne hs
    have hiz : i ≠ z := by rintro rfl; exact hz hi
    obtain ⟨σ,g,hg,ho,he,hx,hw⟩ :=
      ih (s.erase i) (erase_ssubset hi) ht i (notMem_erase _ _)
    let τ := σ.trans (Equiv.swap i z)
    let v (j : I) := if j=i then -(∑ a ∈ s, f a) else g j
    have hσ : σ z = z := he z (by simp [hz]) hiz.symm
    have hi₀ : g i = 0 := ho i (notMem_erase _ _)
    have hz₀ : g z = 0 := ho z (by simp [hz])
    have heq (j : I) (hj : j ≠ z) : v (τ j) = g (σ j) := by
      by_cases hji : σ j = i
      · simp [τ,v,hji,hiz.symm,hi₀,hz₀]
      have hjz : σ j ≠ z := fun e => hj (σ.injective (e.trans hσ.symm))
      simp [τ,v,Equiv.swap_apply_of_ne_of_ne hji hjz,hji]
    refine ⟨τ,v,?_,?_,?_,?_,?_⟩
    · intro j
      by_cases h : j = i <;> simp [v,h,hs,hg]
    · intro j hj
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      simp [v,hji,ho j (by simp [hj])]
    · intro j hj hjz
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      simp [τ,he j (by simp [hj]) hji,Equiv.swap_apply_of_ne_of_ne hji hjz]
    · simp [τ,hσ,v]
    · intro j hj
      rw [heq j (by rintro rfl; exact hz hj)]
      by_cases h : j = i
      · subst j
        rw [hx,sum_erase_eq_sub hi]
        simp [v]
        rw [sub_eq_add_neg,add_comm]
      · simpa [v,h] using hw j (by simp [h,hj])

theorem bounded_cycle [Fintype I] [Nonempty I] (hf : ∀ i, |f i| ≤ B)
    (hs : ∑ j, f j = 0) :
    ∃ (σ : Equiv.Perm I) (g : I → ℝ), (∀ i, |g i| ≤ B) ∧ ∀ i, g (σ i)-g i = f i := by
  obtain ⟨z⟩ := ‹Nonempty I›
  have ht : ∑ j ∈ univ.erase z, f j = -f z := by
    rw [sum_erase_eq_sub (mem_univ _),hs,zero_sub]
  obtain ⟨σ,g,hg,ho,_,hx,hw⟩ := walk hf (univ.erase z)
    (by rw [ht,abs_neg]; exact hf z) z (notMem_erase _ _)
  refine ⟨σ,g,hg,fun i => ?_⟩
  by_cases h : i = z
  · rw [h,hx,ht,neg_neg,ho z (notMem_erase _ _),sub_zero]
  · rw [hw i (by simp [h]),add_sub_cancel_left]

end BoundaryDomains.Moment
