import Statement.Foundations.EffectiveCuts.BranchData
import Theoretical.Foundations.Busy.GraphTransport

/-! # Transport of a weighted branch to the finite vertex numbering -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem label_union_right {V : Type} {n m : ℕ} (G : SimpleGraph (Fin m))
    (H : SimpleGraph V) (e : V ≃ Fin n) :
    (Graph.mk m G).union (label H e) =
      label (G ⊕g H) ((Equiv.sumCongr (Equiv.refl (Fin m)) e).trans finSumFinEquiv) := by
  let k := (Equiv.sumCongr (Equiv.refl (Fin m)) e).trans finSumFinEquiv
  let J := (Graph.mk m G).union (label H e)
  have h : J.G = (label (G ⊕g H) k).G := by
    ext i j
    obtain ⟨x,rfl⟩ := k.surjective i
    obtain ⟨y,rfl⟩ := k.surjective j
    rw [label_adj]
    refine (label_adj (G ⊕g (label H e).G) finSumFinEquiv
      ((Equiv.sumCongr (Equiv.refl _) e) x)
      ((Equiv.sumCongr (Equiv.refl _) e) y)).trans ?_
    cases x <;> cases y <;> simp [label,SimpleGraph.sum_adj]
  exact congrArg (Graph.mk (m+n)) h

theorem UnitGraph.label_branch (U : UnitGraph) (H : Graph) (k M : ℕ) :
    U.branch H k M = label (Clip.clipped H.G U.graph.G k M)
      ((Equiv.sumCongr
        ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)
        (Equiv.refl _)).trans finSumFinEquiv) := by
  cases H with
  | mk n G =>
    unfold UnitGraph.branch Graph.copies
    rw [label_union_right]
    exact label_join _ _ _

end BoundaryDomains.Effective
