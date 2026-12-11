import Theoretical.Machines.BitOracle.BitOracleReplayInput
import Theoretical.Machines.BitOracle.BitOracleReplayOutput
import Theoretical.Rank.EncodingConsumption

namespace NPOracle.BitOracleReplayTM

open Turing StateTransition BitOracleTime BitOracleReplay ThresholdEncoding SATQueryCertificate Polynomial

variable (M : Machine) (mode : Bool)

theorem value_frame (input past : List Bool) :
    value M mode (frame input past) = result M mode (replay M input past) := by
  rw [frame, List.append_assoc, value, readUnary_encode]
  simp

private theorem clock_eval (n : Nat) :
    (clock M mode).eval n = lead n + 1 + 2 * (n + lead n * StackRunSize.machineBound (machine M mode) + 1) := by
  simp only [clock,lead,eval_add,eval_mul,eval_C,eval_X]

private theorem framed (input answers : List Bool) :
    let bits := frame input answers
    ∃ d, RunsIn M mode (initList (machine M mode) bits) d ((clock M mode).eval bits.length) ∧
      d.l = none ∧ d.stk (.inr .output) = value M mode bits := by
  let bits := frame input answers
  let c := replay M input answers
  let q : (machine M mode).K := .inl M.queryStack
  have prep := run_frame M mode input answers
  have size := StackRunSize.length_after_run (machine M mode) prep q
  have fresh : (initList (machine M mode) bits).stk q = [] :=
    BitMachineCompose.init_else (machine M mode) bits (show q ≠ (machine M mode).k₀ from Sum.inl_ne_inr)
  change (c.stk M.queryStack).length ≤ ((initList (machine M mode) bits).stk q).length +
    lead bits.length * StackRunSize.machineBound (machine M mode) at size
  rw [fresh,List.length_nil,Nat.zero_add] at size
  obtain ⟨d,run,stop,out⟩ := run_result M mode c
  refine ⟨d,widen M mode (follow M mode prep run) ?_,stop,out.trans (value_frame M mode input answers).symm⟩
  rw [clock_eval]
  change lead bits.length + (1 + 2 * ((c.stk M.queryStack).length + 1)) ≤ lead bits.length + 1 +
    2 * (bits.length + lead bits.length * StackRunSize.machineBound (machine M mode) + 1)
  omega

private theorem no_header (bits : List Bool) (h : readUnary bits = none) :
    bits = List.replicate bits.length true := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    cases b with
    | false => cases h
    | true =>
      have empty : readUnary bits = none := by simpa [readUnary] using h
      rw [List.length_cons,List.replicate_succ,← ih empty]

/-- The same linear clock covers every reply sequence, as well as arbitrary
non-frames. A missing delimiter or a short body yields the empty word. -/
theorem total (bits : List Bool) :
    ∃ d : Cfg M, Nonempty (EvalsToInTime (machine M mode).step (initList (machine M mode) bits)
      (some d) ((clock M mode).eval bits.length)) ∧ d.l = none ∧ d.stk (.inr .output) = value M mode bits := by
  cases parsed : readUnary bits with
  | none =>
    refine ⟨rejected M bits.length [],?_,rfl,?_⟩
    · have h := no_separator M mode bits.length
      rw [← no_header bits parsed] at h
      exact widen M mode h (by rw [clock_eval]; unfold lead; omega)
    · rw [value,parsed]; rfl
  | some pair =>
    obtain ⟨n,raw⟩ := pair
    have input := readUnary_prefix parsed
    by_cases fit : n ≤ raw.length
    · have split : bits = frame (raw.take n) (raw.drop n) := by
        rw [frame,List.length_take,min_eq_left fit,List.append_assoc,List.take_append_drop,input]
      rw [split]
      exact framed M mode _ _
    · obtain ⟨extra,h⟩ : ∃ extra, n = raw.length + (extra+1) := ⟨n - raw.length - 1,by omega⟩
      refine ⟨rejected M extra raw.reverse,?_,rfl,?_⟩
      · rw [input,h]
        refine widen M mode (truncated M mode raw extra) ?_
        rw [clock_eval,List.length_append,unary_length]
        unfold lead
        omega
      · rw [value,parsed]
        simp only [ite_eq_right fit]
        rfl

/-- Clean every auxiliary stack before handing the result to a subsequent
machine. The clock includes the final cleanup and depends on the full frame. -/
noncomputable def generator : Generator where
  machine := BitMachineClean.machine (machine M mode) (BitMachineClean.workSlots (machine M mode))
  inputBool := rfl
  outputBool := rfl
  generate := value M mode
  clock := BitMachineClean.clock (machine M mode) (clock M mode)
  runs bits := by
    let A := machine M mode
    obtain ⟨d,run,halt,output⟩ := total M mode bits
    have h := BitMachineClean.clean_clock A bits d _ run halt
    have same : (BitMachineClean.clock A (clock M mode)).eval bits.length =
        (clock M mode).eval bits.length + (BitMachineClean.workSlots A).length *
          (bits.length + (clock M mode).eval bits.length * StackRunSize.machineBound A + 1) + 3 := by
      simp [BitMachineClean.clock]
    have eq : d.stk A.k₁ = value M mode bits := output
    rw [eq] at h
    exact same.symm ▸ h

theorem generate (input replies : List Bool) :
    (generator M mode).generate (frame input replies) = result M mode (replay M input replies) :=
  value_frame M mode input replies

end NPOracle.BitOracleReplayTM
