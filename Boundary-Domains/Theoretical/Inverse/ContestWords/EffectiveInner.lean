import Statement.Inverse.CounterCode.ContestRows
import Theoretical.Foundations.Oracle.NatRules

import Theoretical.Foundations.Oracle.AtomLogic

/-! # The within-question pairs are computable from their owners -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Payment Effective
variable {C : Contest} {L : ℕ → Contest}

theorem inside_run (h : ContestData L) :
    Computes Zero (fun z : ℕ × ℕ × ℕ => inside (L z.1) z.2.1 z.2.2) := by
  exact (Run.snd.left.nlt Run.snd.right).and
    ((h.owner.comp (Run.fst.pair Run.snd.left)).neqNat
      (h.owner.comp (Run.fst.pair Run.snd.right)))

theorem inside_fin (C : Contest) (a : Fin C.labels × Fin C.labels) :
    inside C a.1.val a.2.val ↔ a∈C.game.inner := by
  simp [inside,Contest.ownerAt,a.1.isLt,a.2.isLt,Game.inner,Fin.ext_iff]

end BoundaryDomains.Counter
