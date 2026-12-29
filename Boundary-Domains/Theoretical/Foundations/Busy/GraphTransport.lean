import Statement.Foundations.Busy.BusyFamilyData
import Theoretical.Foundations.EffectiveGraphs.LabelEquivalences
import Theoretical.Foundations.Corners.JoinTables

/-! # Joining a labelled graph and a new block -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Saturation

theorem label_join {V : Type} {n m : ℕ} (G : SimpleGraph V)
    (H : SimpleGraph (Fin m)) (e : V ≃ Fin n) :
    (label G e).join ⟨m,H⟩ =
      label (graphJoin G H) ((Equiv.sumCongr e (Equiv.refl (Fin m))).trans finSumFinEquiv) := by
  let k := (Equiv.sumCongr e (Equiv.refl (Fin m))).trans finSumFinEquiv
  let J := (label G e).join ⟨m,H⟩
  have h : J.G = (label (graphJoin G H) k).G := by
    ext i j
    obtain ⟨x,rfl⟩ := k.surjective i
    obtain ⟨y,rfl⟩ := k.surjective j
    rw [label_adj]
    refine (label_adj (graphJoin (label G e).G H) finSumFinEquiv
      ((Equiv.sumCongr e (Equiv.refl _)) x)
      ((Equiv.sumCongr e (Equiv.refl _)) y)).trans ?_
    cases x with
    | inl x =>
      cases y with
      | inl y => exact join_left.trans ((label_adj _ _ x y).trans join_left.symm)
      | inr y => exact iff_of_true (join_cross _ _) (join_cross _ _)
    | inr x =>
      cases y with
      | inl y => exact iff_of_true (join_cross _ _).symm (join_cross _ _).symm
      | inr y => exact join_right.trans join_right.symm
  exact congrArg (Graph.mk (n+m)) h

theorem Samples.core_label (F : Samples) (e : ℕ) :
    F.core e =
      label (base (F.table e).G (F.m e))
        ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv) := by
  exact label_join _ _ _

theorem Samples.pad_label (F : Samples) (e n : ℕ) :
    F.pad e n =
      label (padded (F.table e).G (F.m e) (n-F.N e))
        ((Equiv.sumCongr
          ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)
          (Equiv.refl _)).trans finSumFinEquiv) := by
  unfold Samples.pad
  rw [F.core_label]
  exact label_join _ _ _

end BoundaryDomains.Effective
