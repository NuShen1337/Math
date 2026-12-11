import Theoretical.Witness.RawLayerThresholdSetup

namespace NPOracle.OracleDiagonal.RawLayerThresholdTM

open Turing NondeterministicTime StackPhaseLink

theorem mark_step (O : Oracle) (b : Bool) {a c : ClockedLayerMarkTM.Cfg}
    (move : ClockedLayerMarkTM.step O b a = some c) : step O b (markImage a) = some (markImage c) := by
  obtain ⟨l, reg, tp⟩ := a
  cases l with
  | none => cases move
  | some l =>
    cases l with
    | guess =>
      change TM2.step (instructions b) (markImage ⟨some .guess, reg, tp⟩) = _
      exact embed_step markPhase markSlot_injective (fun _ => rfl) blank
        (ClockedLayerMarkTM.instructions b) (instructions b) (fun _ => rfl) move
    | restore =>
      change TM2.step (instructions b) (markImage ⟨some .restore, reg, tp⟩) = _
      exact embed_step markPhase markSlot_injective (fun _ => rfl) blank
        (ClockedLayerMarkTM.instructions b) (instructions b) (fun _ => rfl) move
    | ask =>
      have result : c = ⟨none, some (O (tp .query)), tp⟩ := (Option.some.inj move).symm
      subst c
      change some (TM2.Cfg.mk (some Label.finish) (.inr (some (O (place markPhase blank tp (.inr ())))) : Register)
        (place markPhase blank tp)) = _
      have tape : place markPhase blank tp (.inr ()) = tp .query := place_here markPhase markSlot_injective blank tp .query
      rw [tape]
      rfl

theorem mark_run {O : Oracle} {a c : ClockedLayerMarkTM.Cfg} {ticks : Nat} (run : Run (ClockedLayerMarkTM.step O) a ticks c) :
    Run (step O) (markImage a) ticks (markImage c) := by
  induction run with
  | refl => exact .refl _
  | step b move tail ih => exact .step b (mark_step O b move) ih

theorem finish_step (O : Oracle) (b : Bool) {c : ClockedLayerMarkTM.Cfg} (halt : c.l = none) :
    step O b (markImage c) = some (finishImage c) := by
  obtain ⟨label, _, _⟩ := c
  cases halt
  rfl

theorem frozen (O : Oracle) (b : Bool) (c : Cfg) (halt : c.l = none) : step O b c = none := by
  obtain ⟨label, _, _⟩ := c
  cases halt
  rfl

theorem frozen_run {O : Oracle} {a b : Cfg} {time : Nat} (h : Run (step O) a time b) (stop : a.l = none) :
    b = a ∧ time = 0 := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step choice move _ => rw [frozen O choice _ stop] at move; cases move

theorem mark_step_exists (O : Oracle) (b : Bool) (c : ClockedLayerMarkTM.Cfg) {l : ClockedLayerMarkTM.Phase}
    (live : c.l = some l) : ∃ d, ClockedLayerMarkTM.step O b c = some d := by
  obtain ⟨label, reg, tapes⟩ := c
  cases live
  cases l <;> exact ⟨_, rfl⟩

/-- A halted execution from the mark stage must project to the real
one-oracle-call stack computation and its unique final transition. -/
theorem project_mark {O : Oracle} {a : ClockedLayerMarkTM.Cfg} {b : Cfg} {elapsed : Nat}
    (run : Run (step O) (markImage a) elapsed b) (stop : b.l = none) :
    ∃ c ticks, Run (ClockedLayerMarkTM.step O) a ticks c ∧ c.l = none ∧ b = finishImage c ∧ elapsed = ticks + 1 := by
  induction elapsed generalizing a b with
  | zero =>
    cases run
    change some _ = none at stop
    cases stop
  | succ elapsed ih =>
    cases run with
    | @step _ next _ _ choice move tail =>
      cases current : a.l with
      | none =>
        have next_eq := Option.some.inj (move.symm.trans (finish_step O choice current))
        subst next
        have ⟨last, zero⟩ := frozen_run tail rfl
        exact ⟨a, 0, .refl _, current, last, by omega⟩
      | some l =>
        obtain ⟨c, stepC⟩ := mark_step_exists O choice a current
        have next_eq := Option.some.inj (move.symm.trans (mark_step O choice stepC))
        subst next
        obtain ⟨last, n, ran, stopped, final, time⟩ := ih tail stop
        exact ⟨last, n + 1, .step choice stepC ran, stopped, final, by omega⟩

end NPOracle.OracleDiagonal.RawLayerThresholdTM
