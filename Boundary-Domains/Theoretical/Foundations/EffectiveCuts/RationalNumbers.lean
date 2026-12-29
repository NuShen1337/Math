import Theoretical.Foundations.Oracle.RatRules

/-! # Uniform positive common denominators obtained by exact search -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem rational_pair {r : ℚ} (h : 0 ≤ r) :
    ∃ p : ℕ × ℕ, 0 < p.1 ∧ (p.1:ℚ)*r = p.2 := by
  refine ⟨(r.den, r.num.toNat), r.den_pos, ?_⟩
  have e : (r.den : ℚ) * r = r.num := by
    have hq := r.num_div_den
    exact (mul_comm _ _).trans ((div_eq_iff (by positivity)).mp hq).symm
  have hp : (0:ℤ) ≤ r.num := by
    exact_mod_cast (show (0:ℚ) ≤ r.num from e ▸ mul_nonneg (Nat.cast_nonneg _) h)
  rw [e]
  exact_mod_cast (Int.toNat_of_nonneg hp).symm

theorem Run.denominators {r : A → ℚ} (hr : Run X r) (hp : ∀ a, 0 ≤ r a) :
    ∃ s p : A → ℕ, Run X s ∧ Run X p ∧
      ∀ a, 0 < s a ∧ (s a:ℚ)*r a = p a := by
  have hc : Computes X (fun z : A × ℕ × ℕ =>
      0 < z.2.1 ∧ (z.2.1 : ℚ)*r z.1 = z.2.2) :=
    ((Run.const 0).nlt Run.snd.left).and
      ((Run.snd.left.toRat.qmul (hr.comp Run.fst)).qeq Run.snd.right.toRat)
  obtain ⟨u,hu,he⟩ := hc.select (fun a => rational_pair (hp a))
  exact ⟨_,_,hu.left,hu.right,he⟩

end BoundaryDomains.Effective
