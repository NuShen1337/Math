import Theoretical.Foundations.EffectiveGraphs.LabelEquivalences
import Theoretical.Foundations.EffectiveGraphs.PartitionRun

/-! # Computable union of two variable graphs -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {T U : A → Graph}

theorem union_adj (T U : Graph) (i j : Fin (T.n+U.n)) :
    (T.edge i.val j.val ∨
      (T.n ≤ i.val ∧ T.n ≤ j.val ∧ U.edge (i.val - T.n) (j.val - T.n))) ↔
      (T.union U).G.Adj i j := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective j
  unfold Graph.union
  rw [label_adj]
  have hl (u : Fin T.n) : ¬T.n ≤ u.val := Nat.not_le.mpr u.isLt
  have hr (u : Fin U.n) : ¬T.n + u.val < T.n := Nat.not_lt.mpr (Nat.le_add_right _ _)
  cases x <;> cases y <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd, hl, Nat.le_add_right, Nat.add_sub_cancel_left,
      Graph.at_fin, SimpleGraph.sum_adj_inl, SimpleGraph.sum_adj_inr]
  all_goals simp [Graph.edge,hr]

theorem Run.union (ht : Run X T) (hu : Run X U) :
    Run X (fun a => (T a).union (U a)) := by
  have h1 : Run X (fun z : A × ℕ × ℕ => T z.1) := ht.comp Run.fst
  have h2 : Run X (fun z : A × ℕ × ℕ => U z.1) := hu.comp Run.fst
  refine Run.graph_fin (ht.order.nadd hu.order)
    ((h1.edge Run.snd.left Run.snd.right).or ((h1.order.nle Run.snd.left).and
      ((h1.order.nle Run.snd.right).and (h2.edge (Run.snd.left.nsub h1.order)
        (Run.snd.right.nsub h1.order))))) ?_
  exact fun a i j => union_adj _ _ i j

end BoundaryDomains.Effective
