import Theoretical.Foundations.FiniteTestFormula.HeaderScan
import Theoretical.Foundations.FiniteTestFormula.GraphPosition

/-! # A uniform adjacency test on the binary word -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem graph_adjacent {G : A → Graph} (hg : Pull graphInput S G)
    (hx : Quick S x) (hy : Quick S y) : Test S (fun a => (G a).edge (x a) (y a)) := by
  have hu := graph_order.comp hg
  have ht := word_true (hu.succ.add ((hu.mul hx).add hy))
  apply ((hx.lt hu).and ((hy.lt hu).and ht)).ext
  intro a
  rw [← hg.1 a]
  constructor
  · rintro ⟨hi,hj,h⟩
    refine ⟨hi,hj,?_⟩
    have he := (graph_at (G a) ⟨_,hi⟩ ⟨_,hj⟩).symm.trans h
    exact of_decide_eq_true (Option.some.inj he)
  · rintro ⟨hi,hj,h⟩
    exact ⟨hi,hj,(graph_at (G a) ⟨_,hi⟩ ⟨_,hj⟩).trans
      (congrArg some (decide_eq_true h))⟩

end BoundaryDomains.Bounded
