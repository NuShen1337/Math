import Statement.Inverse.CounterCode.ContestRows
import Theoretical.Inverse.PrintLanguage.RecursiveRanges
import Theoretical.Inverse.PrintLanguage.PairedBits

/-! # An effective increasing list from a membership test -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Payment Effective
variable {C : Contest} {L : ℕ → Contest}

theorem filter_print (xs : List ℕ) (p : ℕ → Prop) [DecidablePred p] :
    xs.flatMap (fun i => if p i then [i] else [])=xs.filter (fun i => decide (p i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => by_cases h : p i <;> simp [h,ih]

theorem compute_answers (h : ContestData L) :
    Computable (fun z : ℕ × ℕ => answers (L z.1) z.2) := by
  let b (z : ℕ × ℕ) (i : ℕ) := if (L z.1).ownerAt i=z.2 then [i] else []
  have hb : Computable (fun z : (ℕ × ℕ) × ℕ => b z.1 z.2) := by
    have he : Computable (fun z : (ℕ × ℕ) × ℕ => (L z.1.1).ownerAt z.2) :=
      (compute_two h.owner).comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
    refine (Computable.cond (Primrec.eq.decide.to_comp.comp he (Computable.snd.comp .fst))
      (Computable.list_cons.comp .snd (.const [])) (.const [])).of_eq ?_
    intro z
    by_cases hz : (L z.1.1).ownerAt z.2=z.1.2 <;> simp [b,hz]
  exact (compute_range (v:=b) (h.labels.computable.comp .fst) hb).of_eq
    (fun z => filter_print _ (fun i => (L z.1).ownerAt i=z.2))

end BoundaryDomains.Counter
