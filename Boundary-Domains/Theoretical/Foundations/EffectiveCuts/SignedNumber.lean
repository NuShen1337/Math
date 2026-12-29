import Theoretical.Foundations.EffectiveCuts.RationalNumbers

/-! # Computable signed numerators with a positive denominator -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem Run.clears {r : A → ℚ} (hr : Run X r) :
    ∃ s p b : A → ℕ, Run X s ∧ Run X p ∧ Run X b ∧
      ∀ a, 0 < s a ∧ (s a:ℝ)*(r a:ℝ) = (p a:ℝ) - (b a:ℝ) := by
  obtain ⟨s,v,hs,hv,he⟩ := hr.qabs.denominators (fun _ => abs_nonneg _)
  have hd := (Run.const 0).qle hr
  refine ⟨s,_,_,hs,hd.ite hv (.const 0),hd.ite (.const 0) hv,fun a => ⟨(he a).1,?_⟩⟩
  have h : (s a:ℝ)*|(r a:ℝ)| = (v a:ℝ) := by exact_mod_cast (he a).2
  by_cases hh : 0 ≤ r a
  · rw [abs_of_nonneg (by exact_mod_cast hh)] at h
    simp only [ite_eq_left hh,Nat.cast_zero,sub_zero,h]
  · have hh' : (r a:ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hh)
    rw [abs_of_neg hh',mul_neg] at h
    simp only [ite_eq_right hh,Nat.cast_zero,zero_sub]
    linarith

end BoundaryDomains.Effective
