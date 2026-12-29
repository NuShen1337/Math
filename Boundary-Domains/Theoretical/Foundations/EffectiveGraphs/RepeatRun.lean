import Theoretical.Foundations.EffectiveGraphs.GraphUnion

/-! # Replication using quotient and remainder -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {T : A → Graph} {u : A → ℕ}

theorem copies_adj (T : Graph) (k : ℕ) (i j : Fin (k*T.n)) :
    (i.val / T.n = j.val / T.n ∧ T.edge (i.val % T.n) (j.val % T.n)) ↔
      (T.copies k).G.Adj i j := by
  exact and_congr (Fin.val_inj (a:=i.divNat) (b:=j.divNat))
    (Graph.at_fin (U:=T) i.modNat j.modNat)

theorem Run.copies (ht : Run X T) (hu : Run X u) :
    Run X (fun a => (T a).copies (u a)) := by
  have hg : Run X (fun z : A × ℕ × ℕ => T z.1) := ht.comp Run.fst
  refine Run.graph_fin (hu.nmul ht.order)
    (((Run.snd.left.ndiv hg.order).neqNat (Run.snd.right.ndiv hg.order)).and
      (hg.edge (Run.snd.left.nmod hg.order) (Run.snd.right.nmod hg.order))) ?_
  exact fun a i j => copies_adj _ _ i j

end BoundaryDomains.Effective
