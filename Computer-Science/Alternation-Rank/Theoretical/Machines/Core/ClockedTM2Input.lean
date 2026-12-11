import Theoretical.Machines.Core.ClockedTM2InputModel
import Theoretical.Machines.Core.ClockedTM2Machine

namespace NPOracle.ClockedTM2Budget.Input

open Turing NondeterministicTime
open Machine (UniformRun)

variable {K Λ σ Choice : Type} {Γ : K → Type} [DecidableEq K]
variable {program : Choice → Λ → TM2.Stmt Γ Λ σ} {input : K} {letter : Bool → Γ input} {main : Λ}

private abbrev Trace := UniformRun (step program input letter main)

private theorem append_uniform {S C : Type} {next : C → S → Option S} {a b c : S} {m n : Nat}
    (p : UniformRun next a m b) (q : UniformRun next b n c) : UniformRun next a (m + n) c := by
  induction p with
  | refl a => simpa only [Nat.zero_add] using q
  | @step a b c m one more ih =>
    simpa only [Nat.add_right_comm m 1 n] using UniformRun.step one (ih q)

local macro "frame_step" : tactic =>
  `(tactic| simp [step, instructions, TM2.step, TM2.stepAux, config, Machine.tapes, pop, set, invalid, ThresholdEncoding.unary]
    <;> congr <;> funext k <;> cases k with
    | inl j => cases j <;> rfl
    | inr j => cases j <;> rfl)

private theorem seed (r : σ) (f : FrontTapes) (orig : Machine.Tapes Γ) (fuel : List Bool) :
    Trace (program := program) (input := input) (letter := letter) (main := main)
      (config .seed r f orig fuel) 1 (config .exponent r f orig (true :: fuel)) :=
  .step (fun _ => by frame_step) (.refl _)

private theorem exponent_field (r : σ) (f : FrontTapes) (orig : Machine.Tapes Γ) (fuel rest : List Bool) (width : Nat) :
    Trace (program := program) (input := input) (letter := letter) (main := main)
      (config .exponent r { f with raw := ThresholdEncoding.unary width ++ rest } orig fuel) (width + 1)
      (config .width r { f with raw := rest } orig (List.replicate width false ++ fuel)) := by
  induction width generalizing fuel with
  | zero => exact .step (fun _ => by frame_step) (.refl _)
  | succ width ih =>
    have tape : List.replicate (width + 1) false ++ fuel = List.replicate width false ++ false :: fuel := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [tape]
    refine .step (fun _ => ?_) (ih (false :: fuel))
    simp only [ThresholdEncoding.unary, List.replicate_succ, List.cons_append]
    frame_step

private theorem data_field (r : σ) (f : FrontTapes) (orig : Machine.Tapes Γ) (fuel rest : List Bool) (length : Nat) :
    Trace (program := program) (input := input) (letter := letter) (main := main)
      (config .width r { f with raw := ThresholdEncoding.unary length ++ rest } orig fuel) (length + 1)
      (config .collect r { f with raw := rest, width := List.replicate length true ++ f.width } orig fuel) := by
  induction length generalizing f with
  | zero => exact .step (fun _ => by frame_step) (.refl _)
  | succ length ih =>
    have width : List.replicate (length + 1) true ++ f.width = List.replicate length true ++ true :: f.width := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [width]
    refine .step (fun _ => ?_) (ih { f with width := true :: f.width })
    simp only [ThresholdEncoding.unary, List.replicate_succ, List.cons_append]
    frame_step

private theorem collect (r : σ) (f : FrontTapes) (orig : Machine.Tapes Γ) (fuel data suffix : List Bool) :
    Trace (program := program) (input := input) (letter := letter) (main := main)
      (config .collect r { f with raw := data ++ suffix, width := List.replicate data.length true } orig fuel) (data.length + 1)
      (config .clear r { f with raw := suffix, width := [], reversed := data.reverse ++ f.reversed } orig fuel) := by
  induction data generalizing f with
  | nil => exact .step (fun _ => by frame_step) (.refl _)
  | cons bit data ih =>
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    refine .step (fun _ => ?_) (ih { f with reversed := bit :: f.reversed })
    cases bit <;> simp only [List.replicate_succ, List.cons_append] <;> frame_step

private theorem clear_suffix (r : σ) (f : FrontTapes) (orig : Machine.Tapes Γ) (fuel suffix : List Bool) :
    Trace (program := program) (input := input) (letter := letter) (main := main)
      (config .clear r { f with raw := suffix } orig fuel) (suffix.length + 1)
      (config .restore r { f with raw := [] } orig fuel) := by
  induction suffix with
  | nil => exact .step (fun _ => by frame_step) (.refl _)
  | cons bit tail ih =>
    exact .step (fun _ => by cases bit <;> frame_step) ih

private theorem restore (r : σ) (f : FrontTapes) (orig : Machine.Tapes Γ) (fuel reverse : List Bool) :
    Trace (program := program) (input := input) (letter := letter) (main := main)
      (config .restore r { f with reversed := reverse } orig fuel) (reverse.length + 1)
      (config (.run (.borrow main)) r { f with reversed := [] }
        (Function.update orig input (reverse.reverse.map letter ++ orig input)) fuel) := by
  induction reverse generalizing orig with
  | nil =>
    simp only [List.reverse_nil, List.map_nil, List.nil_append, Function.update_eq_self]
    exact .step (fun _ => by frame_step) (.refl _)
  | cons bit reverse ih =>
    have next := ih (Function.update orig input (letter bit :: orig input))
    simp only [Function.update_self, Function.update_idem] at next
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append]
    refine .step (fun _ => ?_) next
    cases bit <;>
      simp [step, instructions, TM2.step, TM2.stepAux, config, Machine.tapes, pop, set] <;>
      funext slot <;>
      cases slot with
      | inl s => cases s <;> rfl
      | inr s =>
        cases s with
        | base k =>
          by_cases eq : k = input
          · subst k; simp
          · simp [Function.update_of_ne, eq]
        | fuel | scratch => rfl

theorem fuel_word_value (exponent : Nat) : BinaryWord.littleValue (fuelWord exponent) = 2 ^ exponent := by
  induction exponent with
  | zero => rfl
  | succ e ih =>
    simp only [fuelWord, List.replicate_succ, List.cons_append, BinaryWord.littleValue, Bool.false_eq_true,
      ite_false, Nat.add_zero, Nat.pow_succ]
    rw [show BinaryWord.littleValue (List.replicate e false ++ [true]) = 2 ^ e from ih, Nat.mul_comm]

/-- The initialization scans the raw frame, constructs the exact
binary clock, and writes the payload into the ordinary machine's input
stack. The suffix can include the tiling's padding and end marker. -/
theorem parse_input_frame (r : σ) (exponent : Nat) (data suffix : List Bool) :
    Trace (program := program) (input := input) (letter := letter) (main := main)
      (config .seed r { raw := inputFrame exponent data suffix } (fun _ => []) [])
      (exponent + 3 * data.length + suffix.length + 6)
      (config (.run (.borrow main)) r {} (Function.update (fun _ => []) input (data.map letter)) (fuelWord exponent)) := by
  let raw := inputFrame exponent data suffix
  have begin : Trace (program := program) (input := input) (letter := letter) (main := main)
      (config .seed r { raw := raw } (fun _ => []) []) 1
      (config .exponent r { raw := raw } (fun _ => []) [true]) := seed _ _ _ _
  have clock : Trace (program := program) (input := input) (letter := letter) (main := main)
      (config .exponent r { raw := raw } (fun _ => []) [true]) (exponent + 1)
      (config .width r { raw := ThresholdEncoding.unary data.length ++ (data ++ suffix) } (fun _ => []) (fuelWord exponent)) := by
    simpa only [raw, inputFrame, List.append_assoc, fuelWord] using
      (exponent_field (program := program) (input := input) (letter := letter) (main := main)
        r {} (fun _ => []) [true] (ThresholdEncoding.unary data.length ++ (data ++ suffix)) exponent)
  have width := data_field (program := program) (input := input) (letter := letter) (main := main)
    r {} (fun _ => []) (fuelWord exponent) (data ++ suffix) data.length
  have take := collect (program := program) (input := input) (letter := letter) (main := main)
    r {} (fun _ => []) (fuelWord exponent) data suffix
  have clear := clear_suffix (program := program) (input := input) (letter := letter) (main := main)
    r { reversed := data.reverse } (fun _ => []) (fuelWord exponent) suffix
  have put := restore (program := program) (input := input) (letter := letter) (main := main)
    r {} (fun _ => []) (fuelWord exponent) data.reverse
  simp only [List.append_nil] at width take
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at put
  have all := append_uniform (append_uniform (append_uniform (append_uniform (append_uniform begin clock) width) take) clear) put
  convert all using 1
  omega

end NPOracle.ClockedTM2Budget.Input
