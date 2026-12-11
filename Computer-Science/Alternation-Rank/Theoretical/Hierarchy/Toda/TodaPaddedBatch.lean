import Theoretical.Hierarchy.Toda.TodaPaddedBatchModel
import Theoretical.Hierarchy.Toda.TodaBatch

namespace NPOracle.TodaExistential.Timed.PaddedBatch

open Turing BitOracleTime BitOracleReplace RawSATBatch BinaryResidue

variable {M : Machine} {a b : M.base.Cfg} {O F : List Bool → Bool} {t : Nat}
  {qs : List (List Bool)}

private theorem preserve (run : Trace (M.step O) M.queryAt a b t qs)
    (same : ∀ w ∈ qs, O w = F w) : Trace (M.step F) M.queryAt a b t qs := by
  induction run with
  | refl => exact .refl _
  | @next a c b n qs h _ ih =>
    refine Trace.next ?_ (ih (fun w hw => same w (List.mem_append_right _ hw)))
    obtain ⟨l,r,s⟩ := a
    cases l with
    | none => cases h
    | some l =>
      cases ask : M.calls l with
      | false => simpa only [Machine.step,ask,Bool.false_eq_true,ite_false] using! h
      | true =>
        have e := same ((s M.queryStack).map M.queryAlphabet) (by simp [Machine.queryAt,ask])
        simpa only [Machine.step,ask,ite_true,e] using! h

private theorem limits (run : Trace (M.step O) M.queryAt a b t qs) :
    qs.length ≤ t ∧ ∀ w ∈ qs, w.length ≤ (a.stk M.queryStack).length + t * pushBound M := by
  induction run with
  | refl => simp
  | @next a c b t qs h _ ih =>
    constructor
    · have size : (M.queryAt a).toList.length ≤ 1 := by cases M.queryAt a <;> simp
      rw [List.length_append]
      omega
    intro w hw
    rcases List.mem_append.mp hw with hit | hit
    · have e : M.queryAt a = some w := by simpa using hit
      obtain ⟨l,r,s⟩ := a
      cases l with
      | none => cases e
      | some l =>
        cases ask : M.calls l <;> simp [Machine.queryAt,ask] at e
        rw [← e,List.length_map]
        exact Nat.le_add_right _ _
    · have g := source_step_length h M.queryStack
      have l := ih.2 w hit
      rw [Nat.succ_mul]
      omega

variable (A : PolynomialSATBatchDecision)

theorem output_agrees (w : List Bool) (r : Transcript (A.coins.eval w.length))
    (same : ∀ u ∈ A.batch w r, O u = F u) : A.output O w r = A.output F w r := by
  obtain ⟨c,⟨_,_,p⟩,h₁,o₁⟩ := A.runs O w r
  obtain ⟨d,⟨_,_,s⟩,h₂,o₂⟩ := A.runs F w r
  have stop (x : A.machine.base.Cfg) (h : x.l = none) : A.machine.step F x = none := by
    simp only [Machine.step,h]
  have e := ((preserve p same).unique_at_halt (stop c h₁) s (stop d h₂)).1
  subst d
  exact (List.cons.inj (o₁.symm.trans o₂)).1

variable (N : Nat)

theorem batch_bounds (w : List Bool) (hw : w.length ≤ N) (r : Transcript (A.coins.eval w.length)) :
    (A.batch w r).length < slots A N ∧ ∀ u ∈ A.batch w r, u.length ≤ width A N := by
  obtain ⟨_,⟨t,ht,path⟩,_⟩ := A.runs answerBit w r
  have tim := ht.trans (nat_polynomial_eval_monotone A.time hw)
  obtain ⟨count,each⟩ := limits path
  refine ⟨Nat.lt_succ_of_le (count.trans tim),fun u hu => (each u hu).trans ?_⟩
  let M := A.machine
  let bits := (beforeInput w r).map M.inputAlphabet.symm
  have init : ((initList M.base bits).stk M.queryStack).length ≤ (beforeInput w r).length := by
    by_cases h : M.queryStack = M.base.k₀
    · rw [h,BitMachineCompose.init_at,List.length_map]
    · rw [BitMachineCompose.init_else _ _ h]; exact Nat.zero_le _
  rw [before_input_length] at init
  exact Nat.add_le_add (init.trans (Nat.add_le_add (by omega) (nat_polynomial_eval_monotone A.coins hw)))
    (Nat.mul_le_mul_right _ tim)

theorem query_bound (w : List Bool) (hw : w.length ≤ N) (r : Transcript (A.coins.eval N))
    (i : Fin (slots A N)) : (query A N w r i).length ≤ width A N := by
  unfold query
  by_cases h : i.val < (A.batch w (tape A N w r)).length
  · rw [List.getElem?_eq_getElem h,Option.getD_some]
    exact (batch_bounds A N w hw _).2 _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]
    exact Nat.zero_le _

theorem response (w : List Bool) (hw : w.length ≤ N) (r : Transcript (A.coins.eval N))
    (O : List Bool → Bool) :
    (simulator A N).output w r (fun i => O ((simulator A N).query w r i)) =
    A.output O w (tape A N w r) := by
  apply output_agrees
  intro u hu
  have lt := List.idxOf_lt_length_of_mem hu
  have fit := lt.trans (batch_bounds A N w hw _).1
  simp only [simulator,lookup,dite_eq_left fit,query,List.getElem?_eq_getElem lt,
    Option.getD_some,List.getElem_idxOf]

theorem error {L : List Bool → Prop} (factor : Nat)
    (good : ∀ w : List Bool, factor * eventCount (Transcript (A.coins.eval w.length))
      (fun t => A.output answerBit w t ≠ characteristic L w) ≤ Fintype.card (Transcript (A.coins.eval w.length)))
    (w : List Bool) (hw : w.length ≤ N) :
    factor * eventCount (Transcript (A.coins.eval N)) (fun t =>
      (simulator A N).output w t (fun i => answerBit ((simulator A N).query w t i)) ≠
        characteristic L w) ≤ Fintype.card (Transcript (A.coins.eval N)) := by
  have h := nat_polynomial_eval_monotone A.coins hw
  simp only [response A N w hw,tape,dite_eq_left h]
  exact RandomQuery.prefix_bound h _ _ (good w)

end NPOracle.TodaExistential.Timed.PaddedBatch
