import Theoretical.Foundations.EffectiveCuts.SignedNumber

/-! # Clearing denominators by an arbitrarily large multiple -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem Run.multiple {r : A → ℚ} {l : A → ℕ} (hr : Run X r) (hl : Run X l) :
    ∃ s p b : A → ℕ, Run X s ∧ Run X p ∧ Run X b ∧
      ∀ a, l a < s a ∧ (s a:ℝ)*(r a:ℝ) = (p a:ℝ) - (b a:ℝ) := by
  obtain ⟨s,p,b,hs,hp,hb,he⟩ := hr.clears
  refine ⟨_,_,_,hl.succ.nmul hs,hl.succ.nmul hp,hl.succ.nmul hb,fun a => ⟨?_,?_⟩⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ (he a).1)
  · rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,mul_assoc,(he a).2,mul_sub]

end BoundaryDomains.Effective
