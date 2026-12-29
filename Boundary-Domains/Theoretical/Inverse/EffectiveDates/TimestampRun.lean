import Theoretical.Inverse.EffectiveDates.PaymentDates
import Theoretical.Inverse.PrintedWords.OrdinaryDate
import Theoretical.Foundations.Oracle.OracleSearch
import Theoretical.Foundations.Oracle.OracleLoop

/-! # An effective search for the next marker and iteration without an oracle -/

namespace BoundaryDomains.Counter

open Effective

variable {p : Cmd}

theorem nextDate_run (h : KeepsPrinting p) : Run Zero (nextDate p h) := by
  have hm := end_computable (engine p) (tag p)
  have he : Computes Zero (fun z : ℕ × ℕ => (printer p z.2).endRow = true) := by
    refine ((hm.comp Run.snd).neqNat (.const 1)).ext ?_
    intro z
    simp [printer]
  have hr := (Run.fst.nle Run.snd).and he
  have same {P : ℕ → Prop} {a b : DecidablePred P} (he : ∃ i, P i) :
      @Nat.find P a he = @Nat.find P b he := by rw [Subsingleton.elim a b]
  exact (hr.first h).ext fun a => same (h a)

theorem timestamp_run (h : KeepsPrinting p) : Run Zero (timestamp p h) := by
  refine Run.id.loop (T:=fun _ : ℕ => timestamp p h)
    (step:=fun z => nextDate p h (z.2.2+1)) (.const (timestamp p h 0))
    ((nextDate_run h).comp Run.snd.right.succ) ?_
  intro _ i
  rw [timestamp]

end BoundaryDomains.Counter
