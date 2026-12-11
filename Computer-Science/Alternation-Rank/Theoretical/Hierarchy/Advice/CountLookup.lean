import Theoretical.Machines.BitOracle.BitWriterIndex
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.GetD

namespace NPOracle.BitEmit

variable {A : Type} {s v : A → List Bool}

/-- Compile an arbitrary table on strings shorter than the cutoff.
No computability of the table outside that finite set is required. -/
theorem Writes.lookup (h : Writes s v) (cut : Nat) (table : List Bool → List Bool) :
    Writes s (fun a => if (v a).length < cut then table (v a) else []) := by
  induction cut generalizing table v with
  | zero => simpa using Writes.fixed s []
  | succ n ih =>
    have tail : Writes s (fun a => (v a).tail) :=
      (h.drop (Counts.constant s 1)).eq fun a => by simp
    have yes := ih tail (fun t => table (true::t))
    have no := ih tail (fun t => table (false::t))
    have body := Writes.branch h.head yes no
    refine (Writes.branch ((Counts.constant s 0).lt h.length) body (Writes.fixed s (table []))).eq
      fun a => ?_
    cases v a with
    | nil => simp
    | cons b xs => cases b <;> simp <;> rfl

theorem Writes.lookup_digit (h : Writes s v) {i : A → Nat} (hi : Counts s i)
    (cut : Nat) (f : List Bool → Nat) :
    Tests s (fun a => if (v a).length < cut then (f (v a)).testBit (i a) else false) := by
  refine ((h.lookup cut (fun t => (f t).bits)).bit hi).same fun a => ?_
  by_cases small : (v a).length < cut
  · rw [ite_eq_left small,ite_eq_left small,Nat.testBit_eq_inth,List.getI_eq_getElem?_getD]
    rfl
  · simp [small]

end NPOracle.BitEmit
