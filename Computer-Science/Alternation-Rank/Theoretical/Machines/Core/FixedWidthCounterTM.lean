import Theoretical.Machines.Core.FixedWidthCounterTMModel

namespace NPOracle.FixedWidthCounterTM

open Turing StateTransition

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (a b : Cfg) (k : Nat) : Prop := Nonempty (EvalsToInTime step a (some b) k)

private theorem one {a b : Cfg} (h : step a = some b) : RunsIn a b 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩
private theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (g : RunsIn b c n) :
    RunsIn a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step m n a b (some c) h g⟩
private theorem widen {a b : Cfg} {m n : Nat} (h : RunsIn a b m) (le : m ≤ n) : RunsIn a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

local macro "counter_step" : tactic =>
  `(tactic| simp [step,TM2.step,TM2.stepAux,instructions,config,jump,Function.update] <;>
    congr <;> funext k <;> cases k <;> rfl)

private theorem carry_one (bits : List Bool) (carry : List Unit) :
    step (config (some .increment) none (true::bits) carry) =
      some (config (some .increment) none bits (()::carry)) := by counter_step
private theorem carry_zero (bits : List Bool) (carry : List Unit) :
    step (config (some .increment) none (false::bits) carry) =
      some (config (some .restore) none (true::bits) carry) := by counter_step
private theorem overflow (carry : List Unit) :
    step (config (some .increment) none [] carry) = some (config none none [] carry) := by counter_step
private theorem restore_bit (bits : List Bool) (carry : List Unit) :
    step (config (some .restore) none bits (()::carry)) =
      some (config (some .restore) none (false::bits) carry) := by counter_step
private theorem restore_last (bits : List Bool) :
    step (config (some .restore) none bits []) = some (config none (some true) bits []) := by counter_step

private theorem prepend_replicate {A : Type} (n : Nat) (x : A) (tail : List A) :
    List.replicate n x ++ x :: tail = x :: (List.replicate n x ++ tail) := by
  rw [← show [x] ++ tail = x :: tail from rfl, ← List.append_assoc, ← List.replicate_succ',
    List.replicate_succ, List.cons_append]

private theorem restore_run (carry : List Unit) (bits : List Bool) :
    RunsIn (config (some .restore) none bits carry)
      (config none (some true) (List.replicate carry.length false ++ bits) []) (carry.length+1) := by
  induction carry generalizing bits with
  | nil => exact one (restore_last bits)
  | cons u carry ih =>
    cases u
    simpa only [List.length_cons,List.replicate_succ,List.cons_append,prepend_replicate,Nat.add_comm 1 (carry.length+1)] using
      follow (one (restore_bit bits carry)) (ih (false::bits))

private theorem run_with_carry (bits : List Bool) (carry : List Unit) :
    RunsIn (config (some .increment) none bits carry) (final bits carry) (2*bits.length+carry.length+2) := by
  induction bits generalizing carry with
  | nil => exact widen (one (overflow carry)) (by omega)
  | cons bit bits ih =>
    cases bit with
    | false =>
      have h := follow (one (carry_zero bits carry)) (restore_run carry (true::bits))
      exact widen h (by simp only [List.length_cons]; omega)
    | true =>
      have h := follow (one (carry_one bits carry)) (ih (()::carry))
      have stop : final bits (()::carry) = final (true::bits) carry := by
        cases e : next bits <;> simp [final,next,e,List.replicate_succ,prepend_replicate]
      rw [stop] at h
      exact widen h (by simp only [List.length_cons]; omega)

theorem run_counter (bits : List Bool) :
    Nonempty (EvalsToInTime machine.step (start bits) (some (final bits [])) (2*bits.length+2)) :=
  run_with_carry bits []

theorem value_bound (bits : List Bool) : value bits < 2^bits.length := by
  induction bits with
  | nil => decide
  | cons b bits ih =>
    cases b <;> simp only [value,Bool.toNat_false,Bool.toNat_true,List.length_cons,pow_succ] <;> omega

theorem value_zeros (n : Nat) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,value,ih]

theorem next_spec {bits rest : List Bool} (h : next bits = some rest) :
    rest.length = bits.length ∧ value rest = value bits + 1 := by
  induction bits generalizing rest with
  | nil => cases h
  | cons bit bits ih =>
    cases bit with
    | false => cases h; simp [value,Nat.add_comm]
    | true =>
      cases e : next bits with
      | none => simp [next,e] at h
      | some word =>
        have ⟨len,v⟩ := ih e
        simp only [next,e,Option.map_some,Option.some.injEq] at h
        subst rest
        simp only [List.length_cons,len,value,Bool.toNat_false,Bool.toNat_true,true_and]
        omega

theorem none_spec {bits : List Bool} (h : next bits = none) : value bits + 1 = 2^bits.length := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    cases bit with
    | false => cases h
    | true =>
      cases e : next bits with
      | none =>
        have last := ih e
        simp only [List.length_cons,pow_succ,value,Bool.toNat_true]
        omega
      | some word => simp [next,e] at h

theorem word_unique {a b : List Bool} (width : a.length = b.length) (same : value a = value b) : a = b := by
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp width.symm).symm
  | cons x a ih =>
    cases b with
    | nil => simp at width
    | cons y b =>
      have len : a.length = b.length := Nat.succ.inj width
      cases x <;> cases y <;> simp only [value,Bool.toNat_false,Bool.toNat_true] at same
      · exact congrArg (false :: ·) (ih len (by omega))
      · omega
      · omega
      · exact congrArg (true :: ·) (ih len (by omega))

end NPOracle.FixedWidthCounterTM
