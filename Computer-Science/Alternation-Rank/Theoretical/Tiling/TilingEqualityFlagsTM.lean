import Theoretical.Tiling.TilingEqualityFlagsTMModel
import Theoretical.Tiling.TilingPairRequestsTM

namespace NPOracle.GridTiling.TilingEqualityFlagsTM

open Turing StateTransition

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (x y : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step x (some y) n)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {x y z : Cfg} {p q : Nat} (a : RunsIn x y p) (b : RunsIn y z q) :
    RunsIn x z (p + q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q x y (some z) a b⟩

private def withCount (s : Tapes) (half : Half) (n : List Unit) : Tapes :=
  { s with count := Function.update s.count half n }

private def addFlags (s : Tapes) (bits : List Bool) : Tapes :=
  { s with rows := bits ++ s.rows, columns := bits ++ s.columns }

private def resumed (half : Half) (s : Tapes) : Cfg :=
  match half with
  | .before => config none s
  | .after => ready (.emit .before) (addFlags s [true])

local macro "flags_step" : tactic =>
  `(tactic| simp [step, ready, config, instructions, emit, jump, readUnit, withCount, addFlags, resumed,
      List.replicate_succ, TM2.step, TM2.stepAux, Function.update] <;> funext k <;>
    cases k with | count half => cases half <;> rfl | _ => rfl)

private theorem emit_unit (s : Tapes) (half : Half) (n : Nat) :
    step (ready (.emit half) (withCount s half (List.replicate (n+1) ()))) =
      some (ready (.emit half) (withCount (addFlags { s with saved := () :: s.saved } [false])
        half (List.replicate n ()))) := by cases half <;> flags_step

private theorem emit_end (s : Tapes) (half : Half) :
    step (ready (.emit half) (withCount s half [])) = some (ready (.restore half) (withCount s half [])) := by
  cases half <;> flags_step

private theorem emit_run (s : Tapes) (half : Half) (n : Nat) :
    RunsIn (ready (.emit half) (withCount s half (List.replicate n ())))
      (ready (.restore half) (withCount
        (addFlags { s with saved := List.replicate n () ++ s.saved } (List.replicate n false)) half []))
      (n+1) := by
  induction n generalizing s with
  | zero => exact one (emit_end s half)
  | succ n ih =>
    have h := thenRun (one (emit_unit s half n)) (ih (addFlags { s with saved := () :: s.saved } [false]))
    simpa only [addFlags, List.replicate_succ', List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (n + 1)] using h

private theorem restore_unit (s : Tapes) (half : Half) (n : Nat) :
    step (ready (.restore half) { s with saved := List.replicate (n+1) () }) =
      some (ready (.restore half) (withCount { s with saved := List.replicate n () } half (() :: s.count half))) := by
  cases half <;> flags_step

private theorem restore_end (s : Tapes) (half : Half) :
    step (ready (.restore half) { s with saved := [] }) = some (resumed half { s with saved := [] }) := by
  cases half <;> flags_step

private theorem restore_run (s : Tapes) (half : Half) (n : Nat) :
    RunsIn (ready (.restore half) { s with saved := List.replicate n () })
      (resumed half (withCount { s with saved := [] } half (List.replicate n () ++ s.count half)))
      (n+1) := by
  induction n generalizing s with
  | zero => simpa [withCount] using one (restore_end s half)
  | succ n ih =>
    have h := thenRun (one (restore_unit s half n)) (ih (withCount s half (() :: s.count half)))
    simpa only [withCount, Function.update_self, Function.update_idem, List.replicate_succ', List.append_assoc,
      List.singleton_append, Nat.add_comm 1 (n + 1)] using h

private theorem phase_run (s : Tapes) (half : Half) (n : Nat) (h : s.count half = List.replicate n ())
    (hs : s.saved = []) :
    RunsIn (ready (.emit half) s) (resumed half (addFlags s (List.replicate n false))) (2 * (n+1)) := by
  have a := emit_run s half n
  have b := restore_run (withCount (addFlags s (List.replicate n false)) half []) half n
  simp only [withCount, addFlags, hs, Function.update_self, Function.update_idem, List.append_nil] at a b
  rw [← h] at a b
  simp only [Function.update_eq_self] at a b
  cases s
  simp_all only
  rw [two_mul]
  exact thenRun a b

/-- Make both equality-flag tapes and preserve the two unary counters. -/
theorem run_flags (before after : Nat) :
    Nonempty (EvalsToInTime machine.step (start before after) (some (final before after))
      (timeBound before after)) ∧ machine.step (final before after) = none := by
  let s : Tapes := { count := counts before after }
  have a := phase_run s .after after rfl rfl
  have b := phase_run (addFlags (addFlags s (List.replicate after false)) [true]) .before before rfl rfl
  have h := thenRun a b
  have clock : 2 * (after + 1) + 2 * (before + 1) = timeBound before after := by unfold timeBound; omega
  rw [clock] at h
  refine ⟨?_, rfl⟩
  change RunsIn (start before after) (final before after) (timeBound before after)
  simpa [start, s, final, resumed, addFlags, flags] using h

theorem flags_eq_equalityFlags {d : Nat} (tile : Fin d) :
    flags tile.val (d - tile.val - 1) = TilingPairRequestsTM.equalityFlags tile := by
  unfold flags TilingPairRequestsTM.equalityFlags
  apply List.ext_getElem
  · have h := tile.isLt
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_ofFn]
    omega
  · intro j before after
    have inRange : j < d := by simpa using after
    have test : (tile == (⟨j, inRange⟩ : Fin d)) = decide (tile.val = j) := by
      by_cases h : tile.val = j
      · have e : tile = ⟨j, inRange⟩ := Fin.ext h
        simp [e]
      · have e : tile ≠ (⟨j, inRange⟩ : Fin d) := fun e => h (congrArg Fin.val e)
        simp [h, e]
    rw [List.getElem_ofFn, test]
    by_cases h : j < tile.val
    · rw [List.getElem_append_left (by simpa using h)]
      simp only [List.getElem_replicate]
      exact (decide_eq_false (by omega)).symm
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h)]
      simp only [List.length_replicate]
      by_cases equal : tile.val = j
      · simp [equal]
      · have idx : j - tile.val ≠ 0 := by omega
        rw [List.getElem_cons]
        simp [idx, equal]

end NPOracle.GridTiling.TilingEqualityFlagsTM
