import Theoretical.Machines.Core.ClockedTM2FrameLoad

namespace NPOracle.ClockedTM2Budget.FrameTM

open Turing StateTransition
open UnaryProductTM (cells)

variable (cs : List Nat) (depth : Nat)

local macro "framing_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, cfg, instructions, pop, slots, TM2.step, TM2.stepAux, jump,
      setActive, cells, List.replicate_succ] <;>
    apply congrArg some <;> congr 1 <;> funext k <;> rcases k with (k | (k | k)) <;> cases k <;> rfl)

private theorem pad_step (data : List Bool) (width remaining copied pad : Nat) :
    let flag := UnaryHornerTM.finalSlot cs.length false
    (machine cs depth).step (cfg (some .padding) (setActive
      {stored := data, exponent := copied, width := width, output := List.replicate pad false} flag (remaining + 1))) =
    some (cfg (some .padding) (setActive
      {stored := data, exponent := copied + 1, width := width, output := List.replicate (pad + 4) false} flag remaining)) := by
  dsimp only
  generalize flag_eq : UnaryHornerTM.finalSlot cs.length false = flag
  cases flag <;>
    simp [machine, FinTM2.step, cfg, instructions, pop, slots, TM2.step, TM2.stepAux, jump,
      setActive, cells, flag_eq, zeros, List.replicate_succ] <;>
    apply congrArg some <;> congr 1 <;> funext k <;> rcases k with (k | (k | k)) <;> cases k <;>
    first | rfl | (rw [flag_eq]; rfl)

private theorem pad_last (data : List Bool) (width exponent pad : Nat) :
    let t : Tapes := {stored := data, exponent := exponent, width := width, output := List.replicate pad false}
    (machine cs depth).step (cfg (some .padding) (setActive t (UnaryHornerTM.finalSlot cs.length false) 0)) =
      some (cfg (some .data) t) := by
  dsimp only
  generalize flag_eq : UnaryHornerTM.finalSlot cs.length false = flag
  cases flag <;>
    simp [machine, FinTM2.step, cfg, instructions, pop, slots, TM2.step, TM2.stepAux, jump, setActive, cells, flag_eq] <;>
    apply congrArg some <;> congr 1 <;> funext k <;> rcases k with (k | (k | k)) <;> cases k <;>
    first | rfl | (simp only [flag_eq]; rfl)

private theorem pad_run (data : List Bool) (width remaining copied pad : Nat) :
    RunsIn cs depth (cfg (some .padding) (setActive
      {stored := data, exponent := copied, width := width, output := List.replicate pad false}
      (UnaryHornerTM.finalSlot cs.length false) remaining))
      (cfg (some .data)
        {stored := data, exponent := copied + remaining, width := width, output := List.replicate (pad + 4 * remaining) false})
      (remaining + 1) := by
  induction remaining generalizing copied pad with
  | zero => simpa only [Nat.add_zero, Nat.mul_zero] using one (pad_last cs depth data width copied pad)
  | succ remaining ih =>
    have run := follow (one (pad_step cs depth data width remaining copied pad)) (ih (copied + 1) (pad + 4))
    rw [show copied + 1 + remaining = copied + (remaining + 1) by omega,
      show pad + 4 + 4 * remaining = pad + 4 * (remaining + 1) by omega,
      Nat.add_comm 1 (remaining + 1)] at run
    exact run

private theorem data_step (b : Bool) (data out : List Bool) (width exponent : Nat) :
    (machine cs depth).step (cfg (some .data) {stored := b :: data, width := width, exponent := exponent, output := out}) =
      some (cfg (some .data) {stored := data, width := width, exponent := exponent, output := b :: out}) := by
  framing_step

private theorem data_last (out : List Bool) (width exponent : Nat) :
    (machine cs depth).step (cfg (some .data) {width := width, exponent := exponent, output := out}) =
      some (cfg (some .width) {width := width, exponent := exponent, output := false :: out}) := by framing_step

private theorem data_run (data out : List Bool) (width exponent : Nat) :
    RunsIn cs depth (cfg (some .data) {stored := data, width := width, exponent := exponent, output := out})
      (cfg (some .width) {width := width, exponent := exponent, output := false :: (data.reverse ++ out)}) (data.length + 1) := by
  induction data generalizing out with
  | nil => simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] using one (data_last cs depth out width exponent)
  | cons b data ih =>
    have run := follow (one (data_step cs depth b data out width exponent)) (ih (b :: out))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (data.length + 1)] using run

private theorem width_step (out : List Bool) (width exponent : Nat) :
    (machine cs depth).step (cfg (some .width) {width := width + 1, exponent := exponent, output := out}) =
      some (cfg (some .width) {width := width, exponent := exponent, output := true :: out}) := by framing_step

private theorem width_last (out : List Bool) (exponent : Nat) :
    (machine cs depth).step (cfg (some .width) {exponent := exponent, output := out}) =
      some (cfg (some .exponent) {exponent := exponent, output := false :: out}) := by framing_step

private theorem extend_cells (n : Nat) (out : List Bool) : cells n ++ true :: out = cells (n + 1) ++ out := by
  simp only [cells, List.replicate_add, List.append_assoc]
  rfl

private theorem width_run (out : List Bool) (width exponent : Nat) :
    RunsIn cs depth (cfg (some .width) {width := width, exponent := exponent, output := out})
      (cfg (some .exponent) {exponent := exponent, output := false :: (cells width ++ out)}) (width + 1) := by
  induction width generalizing out with
  | zero => exact one (width_last cs depth out exponent)
  | succ width ih =>
    have run := follow (one (width_step cs depth out width exponent)) (ih (true :: out))
    rw [extend_cells, Nat.add_comm 1 (width + 1)] at run
    exact run

private theorem exponent_step (out : List Bool) (exponent : Nat) :
    (machine cs depth).step (cfg (some .exponent) {exponent := exponent + 1, output := out}) =
      some (cfg (some .exponent) {exponent := exponent, output := true :: out}) := by framing_step

private theorem exponent_last (out : List Bool) :
    (machine cs depth).step (cfg (some .exponent) {output := out}) = some (cfg none {output := out}) := by framing_step

private theorem exponent_run (out : List Bool) (exponent : Nat) :
    RunsIn cs depth (cfg (some .exponent) {exponent := exponent, output := out})
      (cfg none {output := cells exponent ++ out}) (exponent + 1) := by
  induction exponent generalizing out with
  | zero => exact one (exponent_last cs depth out)
  | succ exponent ih =>
    have run := follow (one (exponent_step cs depth out exponent)) (ih (true :: out))
    rw [extend_cells, Nat.add_comm 1 (exponent + 1)] at run
    exact run

theorem exact_frame (p : Polynomial Nat) (depth : Nat) (data : List Bool) :
    let cs := UnaryHornerTM.coefficientsOf p
    RunsIn cs depth (cfg (some .seed) {raw := data})
      (cfg none {output := Input.paddedFrame depth (p.eval data.length) data}) ((time p).eval data.length) := by
  let cs := UnaryHornerTM.coefficientsOf p
  let width := data.length
  let exponent := p.eval width
  let pad := 4 * (width + depth + 10)
  let suffix := List.replicate (pad + 4 * exponent) false
  have a := load_run cs depth data
  have b := evaluate_run depth p data.reverse (List.replicate pad false) width
  have c := pad_run cs depth data.reverse width exponent 0 pad
  rw [Nat.zero_add] at c
  have d := data_run cs depth data.reverse suffix width exponent
  simp only [List.reverse_reverse, List.length_reverse] at d
  have e := width_run cs depth (false :: (data ++ suffix)) width exponent
  have f := exponent_run cs depth (false :: (cells width ++ false :: (data ++ suffix))) exponent
  have run := follow (follow (follow (follow (follow a b) c) d) e) f
  have clock : (width + 2) + (UnaryHornerTM.clockPolynomial cs 0).eval width + (exponent + 1) +
      (width + 1) + (width + 1) + (exponent + 1) = (time p).eval width := by
    simp only [time, cs, exponent, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  change RunsIn cs depth _ _ ((time p).eval width)
  rw [← clock]
  have word : Input.paddedFrame depth exponent data = cells exponent ++ false :: (cells width ++ false :: (data ++ suffix)) := by
    have len : 4 * (exponent + data.length + depth + 10) = pad + 4 * exponent := by dsimp [pad, width]; omega
    simp [Input.paddedFrame, Input.inputFrame, Input.padding, len, suffix, width, cells,
      ThresholdEncoding.unary, List.append_assoc]
  rw [word]
  exact run

/-- The standard bit transducer produces the entire clock frame, including
the padding needed for the accepting tableau. -/
noncomputable def polynomialFrame (p : Polynomial Nat) (depth : Nat) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) id (fun data => Input.paddedFrame depth (p.eval data.length) data) where
  tm := machine (UnaryHornerTM.coefficientsOf p) depth
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := time p
  outputsFun data := by
    let cs := UnaryHornerTM.coefficientsOf p
    let raw := Input.paddedFrame depth (p.eval data.length) data
    have start : initList (machine cs depth) data = cfg (some .seed) {raw := data} := by
      refine congrArg (TM2.Cfg.mk (some (Label.seed : Label cs.length)) ((false, false) : Register)) ?_
      funext k
      rcases k with (k | (k | k)) <;> cases k <;> rfl
    have finish : haltList (machine cs depth) raw = cfg none {output := raw} := by
      refine congrArg (TM2.Cfg.mk (none : Option (Label cs.length)) ((false, false) : Register)) ?_
      funext k
      rcases k with (k | (k | k)) <;> cases k <;> rfl
    have run := exact_frame p depth data
    change TM2OutputsInTime (machine cs depth) (data.map id) (some (raw.map id)) ((time p).eval data.length)
    simp only [List.map_id, TM2OutputsInTime, Option.map_some, start, finish]
    exact Classical.choice run

end NPOracle.ClockedTM2Budget.FrameTM
