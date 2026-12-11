import Paper.NegativePulseModel
import Paper.CompleteNegative
import Theoretical.Witness.ProbabilityModel
import Mathlib.Algebra.BigOperators.Fin

namespace NPOracle.NegativePulse

variable {n : Nat}

private theorem init_value (x : Transcript (n+1)) :
    binaryValue x = 2 * binaryValue (Fin.init x) + bitValue (x (Fin.last n)) := by
  simpa using binaryValue_snoc (Fin.init x) (x (Fin.last n))

theorem output_eq (f : Transcript n → Bool) : output f = countGadget f := by
  funext x
  let a := Fin.init (Fin.init x)
  let b := Fin.init x (Fin.last n)
  let c := x (Fin.last (n+1))
  change (f a && !b && c) = _
  have val : binaryValue x = 2*(2*binaryValue a + bitValue b) + bitValue c := by
    rw [init_value x,init_value (Fin.init x)]
  unfold countGadget
  rw [val]
  have div : (2*(2*binaryValue a + bitValue b) + bitValue c)/4 = binaryValue a := by
    unfold bitValue
    split <;> split <;> omega
  rw [div,encode_binaryValue]
  generalize binaryValue a = k
  cases b <;> cases c <;> cases f a <;> simp [bitValue] <;> omega

theorem count_eq (f : Transcript n → Bool) :
    acceptingAssignments f = eventCount (Transcript n) (fun a => f a = true) := by
  classical
  let e : Fin (2^n) ≃ Transcript n := {
    toFun i := binaryTranscript n i.val
    invFun x := ⟨binaryValue x,binary_bound x⟩
    left_inv i := Fin.ext ((binaryValue_encode _ _).trans (Nat.mod_eq_of_lt i.isLt))
    right_inv := encode_binaryValue }
  let g := fun k => if f (binaryTranscript n k) then 1 else 0
  have eq (m : Nat) : ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i := by
    induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ,Finset.sum_range_succ,ih]
  unfold acceptingAssignments
  rw [eq,← Fin.sum_univ_eq_sum_range]
  change (∑ i, if f (e i) then 1 else 0) = _
  rw [Equiv.sum_comp e (fun a => if f a then 1 else 0)]
  simp [eventCount,Finset.sum_boole]
  congr 1
  ext a
  simp

theorem rank (f : Transcript n → Bool) :
    IsRank (CompleteNegative (n+2)) (output f) (topSystem _)
      (2 * eventCount (Transcript n) (fun a => f a = true)) := by
  rw [output_eq,← count_eq]
  exact counting_gadget_rank n f

theorem changes (f : Transcript n → Bool) :
    prefixChanges (fun k => output f (binaryTranscript (n+2) k)) (2^(n+2)-1) =
      2 * eventCount (Transcript n) (fun a => f a = true) := by
  have h := complete_negative_change_count (n+2) (output f)
  exact Nat.le_antisymm ((rank f).2 _ h.1) (h.2 _ (rank f).1)

end NPOracle.NegativePulse
