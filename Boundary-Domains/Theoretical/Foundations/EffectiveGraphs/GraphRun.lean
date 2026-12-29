import Theoretical.Foundations.EffectiveGraphs.EdgeRead
import Theoretical.Foundations.Oracle.OracleSearch

/-! # Reconstruction from a size procedure and an adjacency test -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {T U : A → Graph}

theorem family_equality (hn : Run X (fun a => (T a).n))
    (he : Computes X (fun z : A × ℕ × ℕ => (T z.1).edge z.2.1 z.2.2))
    (hu : Run X U) : Computes X (fun a => T a = U a) := by
  have htest : Computes X (fun p : (A × ℕ) × ℕ =>
      (T p.1.1).edge p.1.2 p.2 ↔ (U p.1.1).edge p.1.2 p.2) :=
    (he.comp (Run.fst.left.pair (Run.fst.right.pair Run.snd))).iff
      ((hu.comp Run.fst.left).edge Run.fst.right Run.snd)
  exact ((hn.neqNat hu.order).and ((htest.all_lt (hn.comp Run.fst)).all_lt hn)).ext
    (fun _ => Graph.same.symm)

theorem Run.graph (hn : Run X (fun a => (T a).n))
    (he : Computes X (fun z : A × ℕ × ℕ => (T z.1).edge z.2.1 z.2.2)) :
    Run X T := by
  have hdec : Computes X (fun z : A × Graph => T z.1 = z.2) :=
    family_equality (A:=A × Graph) (T:=fun z => T z.1) (U:=Prod.snd) (hn.comp Run.fst)
      (he.comp (Run.fst.left.pair Run.snd)) Run.snd
  exact Run.of_graph (f:=T) (r:=fun z : A × Graph => T z.1 = z.2) hdec (fun _ _ => Iff.rfl)

theorem Run.geq (ht : Run X T) (hu : Run X U) :
    Computes X (fun a => T a = U a) := by
  exact family_equality ht.order ((ht.comp Run.fst).edge Run.snd.left Run.snd.right) hu

end BoundaryDomains.Effective
