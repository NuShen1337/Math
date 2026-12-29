import Theoretical.Foundations.EffectiveGraphs.GraphUnion

/-! # Complements, empty graphs and complete graphs -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {T : A → Graph} {u : A → ℕ}

theorem Run.empty (hu : Run X u) : Run X (fun a => Graph.empty (u a)) := by
  exact Run.graph_fin hu Computes.reject (fun _ _ _ => Iff.rfl)

theorem Run.complement (ht : Run X T) : Run X (fun a => (T a).complement) := by
  have he : Computes X (fun z : A × ℕ × ℕ =>
      z.2.1 ≠ z.2.2 ∧ ¬ (T z.1).edge z.2.1 z.2.2) :=
    (Run.snd.left.neqNat Run.snd.right).not.and
      ((ht.comp Run.fst).edge Run.snd.left Run.snd.right).not
  apply Run.graph_fin (T:=fun a => (T a).complement) ht.order he
  intro a i j
  exact and_congr (not_congr Fin.val_inj) (not_congr (Graph.at_fin (U:=T a) i j))

theorem Run.clique (hu : Run X u) : Run X (fun a => Graph.clique (u a)) := by
  refine Run.graph_fin hu (Run.snd.left.neqNat Run.snd.right).not ?_
  intro a i j
  exact not_congr Fin.val_inj

end BoundaryDomains.Effective
