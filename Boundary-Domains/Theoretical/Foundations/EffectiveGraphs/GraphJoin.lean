import Theoretical.Foundations.EffectiveGraphs.ComplementRun

/-! # Computing a join as a complemented union -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {T U : A → Graph}

theorem join_complement (T U : Graph) :
    (T.complement.union U.complement).complement = T.join U := by
  unfold Graph.join Graph.union Graph.complement label graphJoin
  dsimp only
  congr 1
  ext i j
  simp only [SimpleGraph.compl_adj,SimpleGraph.comap_adj]
  exact and_congr (not_congr finSumFinEquiv.symm.injective.eq_iff.symm) Iff.rfl

theorem Run.join (ht : Run X T) (hu : Run X U) :
    Run X (fun a => (T a).join (U a)) := by
  exact (ht.complement.union hu.complement).complement.ext
    (fun _ => join_complement _ _)

end BoundaryDomains.Effective
