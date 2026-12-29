import Theoretical.Inverse.ContestWords.SumSlots
import Theoretical.Foundations.Oracle.BoundedSum

/-! # Computing certificate indices by two bounded sums -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ}
  {w w' : List Action}

open Payment Effective
variable {C : Contest} {L : ℕ → Contest}

variable {A : Type} [Alphabet A] {u z x y : A → ℕ}

theorem count_entry (h : ContestData L) (hu : Run Zero u) (hz : Run Zero z)
    (hx : Run Zero x) (hy : Run Zero y) :
    Run Zero (fun a => if crosses (L (u a)) (x a) (y a) ∧
      y a+(L (u a)).labels*x a < z a then (1:ℕ) else 0) := by
  have hc : Computes Zero (fun a => crosses (L (u a)) (x a) (y a)) :=
    h.cross.comp (hu.pair (hx.pair hy))
  exact (hc.and
    ((hy.nadd ((h.labels.comp hu).nmul hx)).nlt hz)).ite (.const 1) (.const 0)

theorem before_run (h : ContestData L) (hu : Run Zero u) (hz : Run Zero z) :
    Run Zero (fun a => crossesBefore (L (u a)) (z a)) := by
  have hl := h.labels.comp hu
  have he := count_entry h (u:=fun a : (A × ℕ) × ℕ => u a.1.1)
    (hu.comp Run.fst.left) (hz.comp Run.fst.left) Run.fst.right Run.snd
  exact (he.nsum (hl.comp Run.fst)).nsum hl

end BoundaryDomains.Counter
