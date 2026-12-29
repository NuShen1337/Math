import Statement.Foundations.RetainedCode.ListedGraphs
import Theoretical.Foundations.GameCoding.ComputablePairs
import Theoretical.Foundations.Oracle.BoundedSum
import Theoretical.Foundations.Oracle.OracleLoop

/-! # Computing old vertex indices by counting and bounded search -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical

variable {A : Type} [Alphabet A] {X : Oracle} {m n d k : ℕ} {G : Arena m n}
variable {H : Games} {e i j : ℕ}

theorem PrintedGames.kept {f u : A → ℕ} (h : PrintedGames H)
    (he : Run Zero f) (hi : Run Zero u) :
    Computes Zero (fun x => H.kept (f x) (u x)) := by
  exact ((Run.const 0).nlt hi).and (h.test he (Run.const 0) hi).not

theorem PrintedGames.width (h : PrintedGames H) : Run Zero H.width := by
  exact (h.questions.nmul h.answers).nadd (Run.const 1)

theorem PrintedGames.before {f u : A → ℕ} (h : PrintedGames H)
    (he : Run Zero f) (hi : Run Zero u) :
    Run Zero (fun x => H.before (f x) (u x)) := by
  exact ((h.kept (he.comp Run.fst) Run.snd).ite (Run.const 1) (Run.const 0)).nsum hi

theorem PrintedGames.restore {f u : A → ℕ} (h : PrintedGames H)
    (he : Run Zero f) (hi : Run Zero u) :
    Run Zero (fun x => H.restore (f x) (u x)) := by
  have he' : Run Zero (fun z : A × ℕ => f z.1) := he.comp Run.fst
  exact (((h.kept he' Run.snd).and
    ((h.before he' Run.snd).neqNat (hi.comp Run.fst))).ite Run.snd
      (Run.const 0)).sup (h.width.comp he)

end BoundaryDomains.Effective
