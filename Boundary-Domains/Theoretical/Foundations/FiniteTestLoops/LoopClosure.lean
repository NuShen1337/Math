import Theoretical.Foundations.FiniteTestLoops.LoopBind

/-! # Iteration of a counter through an explicitly bounded sequence -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem Quick.loop {m : A → ℕ} {step : (A × ℕ) × ℕ → ℕ} {seq : A → ℕ → ℕ}
    (hn : Quick S n) (hm : Quick S m) (hz : Quick S (fun a => seq a 0))
    (hp : Quick (extend (extend S)) step)
    (hb : ∀ a i, i ≤ n a → seq a i ≤ m a)
    (he : ∀ a i, i < n a → step ((a,i),seq a i) = seq a (i+1)) :
    Quick S (fun a => seq a (n a)) := by
  apply (hn.iter hm hz hp).ext
  intro a
  have hit (i : ℕ) (hi : i ≤ n a) :
      iterate (m a) (seq a 0) (fun j v => step ((a,j),v)) i = seq a i := by
    induction i with
    | zero => exact min_eq_right (hb _ _ hi)
    | succ i ih =>
      rw [iterate,ih (by omega),he _ _ hi]
      exact min_eq_right (hb _ _ hi)
  exact hit _ le_rfl

end BoundaryDomains.Bounded
