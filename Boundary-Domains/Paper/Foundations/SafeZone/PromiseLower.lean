import Paper.Foundations.SafeZone.PromiseUpper

/-! # Strict upper signals from the unit-offset family -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem upper_promise {U : UnitGraph} {no : Graph → Prop}
    (hn : Lists X no)
    (hz : ∀ G, U.zone G → G.v = 0 → no G)
    (ho : ∀ G, U.zone G → 1 ≤ G.v → ¬ no G) :
    Lists X (fun p : Threshold => p.1.a < (p.2:ℝ)) := by
  obtain ⟨Y,_,s,hY,_,_,he⟩ := U.cut (by norm_num : (0:ℚ) ≤ 1)
    (Run.fst.left : Run Zero (fun z : Threshold × ℕ => z.1.1)) Run.fst.right Run.snd
  apply (hn.comp hY.lift).exists_code.ext
  intro p
  have hv (j : ℕ) :
      (Y (p,j)).v = max 0 (1 + (s (p,j):ℝ)*(p.1.a-(p.2:ℝ))) := by
    simpa only [Rat.cast_one] using (he (p,j)).2.2.2.2.2
  constructor
  · rintro ⟨j,hj⟩
    by_contra! hf
    apply ho _ (he (p,j)).2.1 _ hj
    rw [hv]
    exact le_max_of_le_right (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hf)))
  · intro hh
    obtain ⟨j,hj⟩ := large_multiplier (sub_pos.mpr hh)
    refine ⟨j,hz _ (he (p,j)).2.1 ?_⟩
    rw [hv]
    apply max_eq_left
    linarith [hj _ (he (p,j)).1]

end BoundaryDomains.Effective
