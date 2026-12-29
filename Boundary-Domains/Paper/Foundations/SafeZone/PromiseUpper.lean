import Statement.Foundations.SafeZone.PromiseInterface
import Paper.Foundations.EffectiveCuts.UniversalCut

/-! # Strict lower signals from the zero-offset family -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem large_multiplier {x : ℝ} (hx : 0 < x) :
    ∃ j : ℕ, ∀ s : ℕ, j < s → 1 ≤ s*x := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1/x)
  exact ⟨j,fun s hs => ((div_lt_iff₀ hx).mp
    (lt_trans hj (Nat.cast_lt.mpr hs))).le⟩

theorem lower_promise {U : UnitGraph} {yes : Graph → Prop}
    (hy : Lists X yes)
    (hz : ∀ G, U.zone G → G.v = 0 → ¬ yes G)
    (ho : ∀ G, U.zone G → 1 ≤ G.v → yes G) :
    Lists X (fun p : Threshold => (p.2:ℝ) < p.1.a) := by
  obtain ⟨Y,_,s,hY,_,_,he⟩ := U.cut (le_refl (0:ℚ))
    (Run.fst.left : Run Zero (fun z : Threshold × ℕ => z.1.1)) Run.fst.right Run.snd
  apply (hy.comp hY.lift).exists_code.ext
  intro p
  have hv (j : ℕ) :
      (Y (p,j)).v = max 0 ((s (p,j):ℝ)*(p.1.a-(p.2:ℝ))) := by
    simpa only [Rat.cast_zero,zero_add] using (he (p,j)).2.2.2.2.2
  constructor
  · rintro ⟨j,hj⟩
    by_contra! hn
    apply hz _ (he (p,j)).2.1 _ hj
    rw [hv]
    exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hn))
  · intro hh
    obtain ⟨j,hj⟩ := large_multiplier (sub_pos.mpr hh)
    refine ⟨j,ho _ (he (p,j)).2.1 ?_⟩
    rw [hv]
    exact le_max_of_le_right (hj _ (he (p,j)).1)

end BoundaryDomains.Effective
