import Theoretical.Foundations.EffectiveCuts.BranchLayout

/-! # Transport for a join of two labelled graphs -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem label_join_both {V W : Type} {n m : ℕ} (G : SimpleGraph V)
    (H : SimpleGraph W) (e : V ≃ Fin n) (f : W ≃ Fin m) :
    (label G e).join (label H f) =
      label (graphJoin G H) ((Equiv.sumCongr e f).trans finSumFinEquiv) := by
  let k := (Equiv.sumCongr e f).trans finSumFinEquiv
  let J := (label G e).join (label H f)
  have h : J.G = (label (graphJoin G H) k).G := by
    ext i j
    obtain ⟨x,rfl⟩ := k.surjective i
    obtain ⟨y,rfl⟩ := k.surjective j
    rw [label_adj]
    refine (label_adj (graphJoin (label G e).G (label H f).G) finSumFinEquiv
      ((Equiv.sumCongr e f) x) ((Equiv.sumCongr e f) y)).trans ?_
    cases x with
    | inl x =>
      cases y with
      | inl y => exact join_left.trans ((label_adj _ _ x y).trans join_left.symm)
      | inr y => exact iff_of_true (join_cross _ _) (join_cross _ _)
    | inr x =>
      cases y with
      | inl y => exact iff_of_true (join_cross _ _).symm (join_cross _ _).symm
      | inr y => exact join_right.trans ((label_adj _ _ x y).trans join_right.symm)
  exact congrArg (Graph.mk (n+m)) h

end BoundaryDomains.Effective
