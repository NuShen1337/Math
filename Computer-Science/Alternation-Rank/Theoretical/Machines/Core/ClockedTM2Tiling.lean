import Theoretical.Machines.Core.ClockedTM2TilingModel
import Theoretical.Machines.Core.ClockedTM2InputRun
import Theoretical.Machines.Core.StackMicrostepReduction

namespace NPOracle.ClockedTM2Budget.Input

open Turing GridTiling NondeterministicTime StackMicrostep
open GridTiling.TapeMachine.BinaryClock (payloadTime payload_time_bounds)
open GridTiling.TapeMachine.BinaryClock.CounterInputTM (inputWord)

private theorem payload_capacity {depth exponent time : Nat} (data : List Bool)
    (bound : time ≤ exponent + 3 * data.length + (padding depth exponent data.length ++ [true]).length + 7 +
        2 ^ exponent * Machine.finishCost (exponent + 1)) :
    (paddedFrame depth exponent data ++ [true]).length + time * depth ≤
      payloadTime (paddedFrame depth exponent data) := by
  let q := exponent + data.length + depth + 10
  let n := (paddedFrame depth exponent data).length
  have hq : 10 ≤ q := by dsimp [q]; omega
  have hd : depth ≤ q := by dsimp [q]; omega
  have hp : (padding depth exponent data.length ++ [true]).length = 4 * q + 1 := by simp [padding, q]
  have hlen : n = exponent + 2 * data.length + 2 + 4 * q := by
    simp [n, paddedFrame, inputFrame, ThresholdEncoding.unary_length, padding, q]
    omega
  have hsetup : exponent + 3 * data.length + (padding depth exponent data.length ++ [true]).length + 7 ≤ 8 * q := by
    rw [hp]
    dsimp [q]
    omega
  have hcost : Machine.finishCost (exponent + 1) ≤ 3 * q := by simp [Machine.finishCost, q]; omega
  have hc : 0 < 2 ^ exponent := Nat.two_pow_pos _
  have ht : time ≤ 2 ^ exponent * (16 * q) := by
    refine bound.trans ?_
    calc
      _ ≤ 8 * q + 2 ^ exponent * (3 * q) := Nat.add_le_add hsetup (Nat.mul_le_mul_left _ hcost)
      _ ≤ 2 ^ exponent * (8 * q) + 2 ^ exponent * (3 * q) := by
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hc) _
      _ = 2 ^ exponent * (8 * q + 3 * q) := (Nat.mul_add _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hwidth : n + 1 ≤ 2 ^ exponent * (16 * q * q) := by
    refine (show n + 1 ≤ 16 * q by rw [hlen]; dsimp [q]; omega).trans ?_
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < q)).trans (Nat.le_mul_of_pos_left _ hc)
  have hdepth := Nat.mul_le_mul ht hd
  rw [Nat.mul_assoc] at hdepth
  have hsmall : n + 1 + time * depth ≤ 2 ^ exponent * (32 * (q * q)) := by
    calc
      _ ≤ 2 ^ exponent * (16 * q * q) + 2 ^ exponent * (16 * q * q) :=
        Nat.add_le_add hwidth hdepth
      _ = _ := by ring
  have hqq : q ≤ 2 ^ q := Nat.le_of_lt Nat.lt_two_pow_self
  have hsquare : 32 * (q * q) ≤ 2 ^ (3 * q) := by
    calc
      _ ≤ 32 * (2 ^ q * 2 ^ q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hqq hqq)
      _ = 2 ^ (5 + q + q) := by
        rw [pow_add (2 : Nat) (5 + q) q, pow_add (2 : Nat) 5 q]
        exact (Nat.mul_assoc 32 _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : 2 ^ exponent * 2 ^ (3 * q) ≤ 2 ^ n := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hclock := (payload_time_bounds (paddedFrame depth exponent data)).1
  change 2 * 2 ^ n + 1 ≤ _ at hclock
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  exact hsmall.trans ((Nat.mul_le_mul_left _ hsquare).trans (hpow.trans (by omega)))

variable {K Λ σ Choice : Type} {Γ : K → Type}
variable [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype Choice] [Fintype σ] [∀ k, Fintype (Γ k)]

/-- A fixed raw four-corner tiling rule table implements exact bounded
acceptance for an arbitrary finite stack program. The exponent and data are
ordinary unary-length fields in the payload; excess tableau time is idle. -/
theorem tiling_word_acceptance (program : Program Γ Λ σ Choice) (input : K) (letter : Bool → Γ input)
    (main : Λ) (r : σ) (test : σ → Bool) (exponent : Nat) (data : List Bool) :
    TilingLanguage (tilingWord program input letter main r test exponent data) ↔
      ∃ final ticks, Run (fun a => TM2.step (program a)) (baseStart input letter main r data) ticks final ∧
        ticks ≤ 2 ^ exponent ∧ final.l = none ∧ test final.var = true := by
  let wrapped := instructions program input letter main
  let depth := instructionClock wrapped
  let bits := paddedFrame depth exponent data
  let n := payloadTime bits
  let s := Machine.Register.mk r none false
  let port : Slot K := .inl .raw
  have start : (payloadStart (Γ := Alphabet Γ) port id (.seed : Label Λ) s (bits ++ [true])).collapse =
      config .seed r { raw := inputFrame exponent data (padding depth exponent data.length ++ [true]) }
        (fun _ => []) [] := by
    refine congrArg (TM2.Cfg.mk (some (.seed : Label Λ)) s) ?_
    funext k
    cases k with
    | inl k =>
      cases k <;> simp [payloadStart, port, bits, paddedFrame, inputFrame, List.append_assoc, Function.update_of_ne]
    | inr k =>
      cases k <;> simp [payloadStart, port, Function.update_of_ne, Machine.tapes]
  have table := (payload_polynomial_reduction (program := wrapped) port id .seed s (accepts test)
    (Fintype.equivFin _)).2 bits
  refine Iff.trans table ?_
  constructor
  · rintro ⟨states, fit, first, halted, yes⟩
    obtain ⟨c, _, run, _, stop, accepted⟩ := payload_trace_sound port id .seed s (accepts test)
      (bits ++ [true]) fit first halted yes
    rw [start] at run
    obtain ⟨valid, output⟩ : c.var.rejected = false ∧ test c.var.base = true := by
      simpa only [accepts, Bool.and_eq_true, Bool.not_eq_true'] using accepted
    obtain ⟨final, ticks, trace, before, halt, reg⟩ := frame_acceptance_sound r exponent data
      (padding depth exponent data.length ++ [true]) run stop valid
    exact ⟨final, ticks, trace, before, halt, by rwa [reg]⟩
  · rintro ⟨final, ticks, trace, before, halt, output⟩
    obtain ⟨c, time, run, le, stop, valid, reg⟩ := frame_acceptance_complete r exponent data
      (padding depth exponent data.length ++ [true]) trace before halt
    rw [← start] at run
    have fit : (bits ++ [true]).length + time * depth ≤ n :=
      payload_capacity data (le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ before) _))
    have t : time * instructionClock wrapped ≤ n := by change time * depth ≤ n; omega
    have w : (bits ++ [true]).length + time * instructionClock wrapped ≤ n + 1 := fit.trans (Nat.le_succ _)
    obtain ⟨states, fitted, first, last⟩ := payload_trace_complete (program := wrapped) port id .seed s
      (bits ++ [true]) run stop t w
    refine ⟨states, fitted, first, ?_, ?_⟩
    · rw [last, State.ofTM2, stop]
    · change accepts test (states (Fin.last n)).control.register = true
      simp [last, State.ofTM2, accepts, valid, reg, output]

end NPOracle.ClockedTM2Budget.Input
