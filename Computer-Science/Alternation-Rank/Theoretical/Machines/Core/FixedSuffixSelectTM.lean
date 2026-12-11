import Theoretical.Machines.Core.FixedSuffixSelectTMModel

namespace NPOracle.FixedSuffixSelectTM

open Turing StateTransition Polynomial

variable {mask : List Bool}

private abbrev Runs (mask : List Bool) (a b : Cfg mask.length) (time : Nat) : Prop :=
  Nonempty (EvalsToInTime (machine mask).step a (some b) time)

private theorem one {a b : Cfg mask.length} (step : (machine mask).step a = some b) : Runs mask a b 1 :=
  ⟨⟨⟨1, step⟩, le_rfl⟩⟩

private theorem follow {a b c : Cfg mask.length} {p q : Nat} (first : Runs mask a b p)
    (second : Runs mask b c q) : Runs mask a c (p + q) := by
  obtain ⟨first⟩ := first
  obtain ⟨second⟩ := second
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine mask).step p q _ _ _ first second⟩

private theorem widen {a b : Cfg mask.length} {p q : Nat} (first : Runs mask a b p) (more : p ≤ q) :
    Runs mask a b q := by
  obtain ⟨r⟩ := first
  exact ⟨⟨r.toEvalsTo, r.steps_le_m.trans more⟩⟩

local macro "suffix_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, config, readBit, writeBit, jump,
    Function.update] <;> congr 2 <;> funext k <;> cases k <;> rfl)

private theorem reverse_step (mask : List Bool) (bit : Bool) (data scratch target : List Bool) :
    (machine mask).step (config (some .reverse) (bit :: data) scratch target) =
      some (config (some .reverse) data (bit :: scratch) target) := by suffix_step

private theorem reverse_done (mask : List Bool) (scratch target : List Bool) :
    (machine mask).step (config (some .reverse) [] scratch target) =
      some (config (some (.select 0)) [] scratch target) := by suffix_step

private theorem restore_step (mask : List Bool) (bit : Bool) (scratch target : List Bool) :
    (machine mask).step (config (some .restore) [] (bit :: scratch) target) =
      some (config (some .restore) [] scratch (bit :: target)) := by suffix_step

private theorem restore_done (mask : List Bool) (target : List Bool) :
    (machine mask).step (config (some .restore) [] [] target) =
      some (config none [] [] target) := by suffix_step

private theorem reverse_run (mask : List Bool) (data scratch target : List Bool) :
    Runs mask (config (some .reverse) data scratch target)
      (config (some (.select 0)) [] (data.reverse ++ scratch) target) (data.length + 1) := by
  induction data generalizing scratch with
  | nil => exact one (reverse_done mask scratch target)
  | cons bit data ih =>
    have run := follow (one (reverse_step mask bit data scratch target)) (ih (bit :: scratch))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (data.length + 1)] using run

private theorem restore_run (mask : List Bool) (scratch target : List Bool) :
    Runs mask (config (some .restore) [] scratch target)
      (config none [] [] (scratch.reverse ++ target)) (scratch.length + 1) := by
  induction scratch generalizing target with
  | nil => exact one (restore_done mask target)
  | cons bit scratch ih =>
    have run := follow (one (restore_step mask bit scratch target)) (ih (bit :: target))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (scratch.length + 1)] using run

private theorem select_step (idx : Fin (mask.length + 1)) (inside : idx.val < mask.length)
    (bit : Bool) (scratch target : List Bool) :
    (machine mask).step (config (some (.select idx)) [] (bit :: scratch) target) =
      some (config (some (.select ⟨idx.val + 1, by omega⟩)) [] scratch
        (if mask[idx.val] then bit :: target else target)) := by
  cases keep : mask[idx.val] <;>
    simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, inside, keep, config, readBit, writeBit, jump,
      Function.update] <;> congr 2 <;> funext k <;> cases k <;> rfl

private theorem select_empty (idx : Fin (mask.length + 1)) (inside : idx.val < mask.length) (target : List Bool) :
    (machine mask).step (config (some (.select idx)) [] [] target) = some (config none [] [] target) := by
  simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, inside, config, readBit, writeBit, jump]
  congr 2
  funext k
  cases k <;> rfl

private theorem select_done (idx : Fin (mask.length + 1)) (outside : ¬idx.val < mask.length)
    (scratch target : List Bool) :
    (machine mask).step (config (some (.select idx)) [] scratch target) =
      some (config (some .restore) [] scratch target) := by
  simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, outside, config, jump]
  rfl

private theorem select_run (mask : List Bool) (idx : Fin (mask.length + 1)) (scratch target : List Bool) :
    Runs mask (config (some (.select idx)) [] scratch target)
      (config none [] [] ((selectReversed (mask.drop idx.val) scratch).reverse ++ target)) (scratch.length + 2) := by
  induction scratch generalizing idx target with
  | nil =>
    by_cases inside : idx.val < mask.length
    · have drop := List.drop_eq_getElem_cons (l := mask) inside
      rw [drop]
      exact widen (one (select_empty idx inside target)) (by decide)
    · have drop := List.drop_eq_nil_of_le (as := mask) (Nat.le_of_not_gt inside)
      rw [drop]
      have run := follow (one (select_done idx inside [] target)) (restore_run mask [] target)
      exact run
  | cons bit scratch ih =>
    by_cases inside : idx.val < mask.length
    · let next : Fin (mask.length + 1) := ⟨idx.val + 1, by omega⟩
      have drop := List.drop_eq_getElem_cons (l := mask) inside
      have step := select_step idx inside bit scratch target
      rw [drop]
      cases keep : mask[idx.val]
      · have run := follow (one (by simpa only [keep, Bool.false_eq_true, ↓reduceIte] using step))
          (ih next target)
        simpa only [selectReversed, keep, Bool.false_eq_true, ↓reduceIte, next, List.length_cons,
          Nat.add_comm 1 (scratch.length + 2)] using run
      · have run := follow (one (by simpa only [keep, ↓reduceIte] using step)) (ih next (bit :: target))
        simpa only [selectReversed, keep, ↓reduceIte, next, List.reverse_cons, List.append_assoc, List.singleton_append,
          List.length_cons, Nat.add_comm 1 (scratch.length + 2)] using run
    · rw [List.drop_eq_nil_of_le (as := mask) (Nat.le_of_not_gt inside)]
      rw [show (bit :: scratch).length + 2 = 1 + ((bit :: scratch).length + 1) by omega]
      exact follow (one (select_done idx inside (bit :: scratch) target)) (restore_run mask (bit :: scratch) target)

private theorem input_config (mask bits : List Bool) :
    initList (machine mask) bits = config (some .reverse) bits [] [] := by
  refine congrArg (TM2.Cfg.mk (some (.reverse : Label mask.length)) (none : Option Bool)) ?_
  funext k
  cases k <;> rfl

private theorem output_config (mask bits : List Bool) :
    haltList (machine mask) bits = config none [] [] bits := by
  refine congrArg (TM2.Cfg.mk (none : Option (Label mask.length)) (none : Option Bool)) ?_
  funext k
  cases k <;> rfl

theorem select_suffix_clock (mask data : List Bool) :
    Nonempty (TM2OutputsInTime (machine mask) data (some (selectSuffix mask data)) (2 * data.length + 3)) := by
  have a := reverse_run mask data [] []
  have b := select_run mask 0 data.reverse []
  simp only [List.append_nil, Fin.val_zero, List.drop_zero, List.length_reverse] at a b
  have execution := follow a b
  have time : data.length + 1 + (data.length + 2) = 2 * data.length + 3 := by omega
  rw [time] at execution
  change Runs mask (initList (machine mask) data) (haltList (machine mask) (selectSuffix mask data)) _
  rw [input_config, output_config]
  exact execution

noncomputable def transducer (mask : List Bool) : TM2ComputableInPolyTime id id (selectSuffix mask) where
  tm := machine mask
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := suffixClock
  outputsFun word := by
    have raw := Classical.choice (select_suffix_clock mask word)
    have stepTime : suffixClock.eval word.length = 2 * word.length + 3 := by simp [suffixClock]
    change TM2OutputsInTime (machine mask) (word.map id) (some ((selectSuffix mask word).map id))
      (suffixClock.eval word.length)
    exact (List.map_id word).symm ▸ (List.map_id (selectSuffix mask word)).symm ▸ stepTime.symm ▸ raw

theorem select_suffix_split (mask front suffix : List Bool) (fits : suffix.length = mask.length) :
    selectSuffix mask (front ++ suffix) = front ++ selectSuffix mask suffix := by
  have select_append (bits mask trail : List Bool) (fit : bits.length = mask.length) :
      selectReversed mask (bits ++ trail) = selectReversed mask bits ++ trail := by
    induction bits generalizing mask with
    | nil =>
      have empty : mask = [] := List.length_eq_zero_iff.mp fit.symm
      subst mask
      rfl
    | cons b bits ih =>
      cases mask with
      | nil => cases fit
      | cons pick mask =>
        have rest : bits.length = mask.length := Nat.succ.inj fit
        cases pick <;> simp [selectReversed, ih mask rest]
  unfold selectSuffix
  rw [List.reverse_append, select_append suffix.reverse mask front.reverse (by simpa only [List.length_reverse] using fits),
    List.reverse_append, List.reverse_reverse]

end NPOracle.FixedSuffixSelectTM
