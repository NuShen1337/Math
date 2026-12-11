import Theoretical.Rank.RankBranchStep

namespace NPOracle.NondeterministicTime.Branch

open Turing StateTransition TodaExistential.Timed Segment

variable (A B : Verifier)

open ThresholdEncoding

variable (t : Work A) (xs : List Bool)

theorem choose_all (acc w : List Bool) :
    Reach (machine A B) (stage A B t .guess (unary w.length ++ xs) acc)
      (stage A B t .restore xs (w.reverse ++ acc)) (w.length+1) := by
  induction w generalizing acc with
  | nil => exact (switch A B t xs acc).reach
  | cons b w ih =>
    have step := Reach.one (M := machine A B) b (guess A B t (unary w.length ++ xs) acc b)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show w.length + 1 + 1 = 1 + (w.length + 1) by omega]
    exact step.then_run (ih (b::acc))

theorem only_choices (acc : List Bool) (k : Nat)
    (h : Stops (machine A B) (stage A B t .guess (unary k ++ xs) acc)) :
    ∃ w : List Bool, w.length = k ∧
      Stops (machine A B) (stage A B t .restore xs (w.reverse ++ acc)) := by
  induction k generalizing acc with
  | zero => exact ⟨[],rfl,(switch A B t xs acc).sound h⟩
  | succ k ih =>
    obtain ⟨i,next⟩ := advance (M := machine A B)
      (a := stage A B t .guess (true::(unary k ++ xs)) acc)
      (f := fun i : Bool => stage A B t .guess (unary k ++ xs) (i::acc))
      (guess A B t (unary k ++ xs) acc) (by intro e; cases e) h
    change Bool at i
    obtain ⟨w,len,ok⟩ := ih (i::acc) next
    refine ⟨i::w,by rw [List.length_cons,len],?_⟩
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ok

theorem restore (acc : List Bool) :
    Forced (machine A B) (stage A B t .restore xs acc)
      (check A B (source A t []) (initList B.tm ((xs.reverse ++ acc).map B.input.symm)))
      (xs.length+1) := by
  induction xs generalizing acc with
  | nil => exact jump A B t acc
  | cons b xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show xs.length + 1 + 1 = 1 + (xs.length + 1) by omega]
    exact (copy A B t xs acc b).join (ih (b::acc))

theorem load (w : List Bool) :
    Forced (machine A B) (stage A B t .restore xs.reverse w)
      (check A B (source A t []) (initList B.tm ((xs ++ w).map B.input.symm))) (xs.length+1) := by
  have h := restore A B t xs.reverse w
  rw [List.reverse_reverse,List.length_reverse] at h
  exact h

end NPOracle.NondeterministicTime.Branch
