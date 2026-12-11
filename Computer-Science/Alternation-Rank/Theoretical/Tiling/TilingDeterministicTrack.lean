import Theoretical.Tiling.TilingMachineTracks
import Theoretical.Tiling.TilingBinaryClock
import Theoretical.Tiling.TilingBinaryClockRun

namespace NPOracle.GridTiling.TapeMachine

variable {Q S : Type} {n time : Nat}

private theorem move_unique (dir : Direction) {old a b : Fin (n + 1)}
    (left : moves dir old a) (right : moves dir old b) : a = b := by
  cases dir
  · apply Fin.ext
    simp only [moves] at left right
    omega
  · exact left.symm.trans right
  · apply Fin.ext
    simp only [moves] at left right
    omega

theorem deterministic_step (command : Q → S → Option (Instruction Q S)) (start a b : Config Q S n)
    (first : step (fun q s instruction => command q s = some instruction) start a)
    (second : step (fun q s instruction => command q s = some instruction) start b) : a = b := by
  obtain ⟨x, chooseX, moveX, doneX⟩ := first
  obtain ⟨y, chooseY, moveY, doneY⟩ := second
  have same := Option.some.inj (chooseX.symm.trans chooseY)
  subst y
  rw [← doneX, ← doneY]
  exact congrArg (start.advance x) (move_unique x.direction moveX moveY)

theorem deterministic_run (command : Q → S → Option (Instruction Q S))
    (a b : Fin (time + 1) → Config Q S n)
    (first : Run (fun q s instruction => command q s = some instruction) a)
    (second : Run (fun q s instruction => command q s = some instruction) b)
    (initial : a 0 = b 0) : a = b := by
  funext t
  induction t using Fin.induction with
  | zero => exact initial
  | succ i ih =>
    have adjacent : i.castSucc.val + 1 = i.succ.val := rfl
    exact deterministic_step command _ _ _ (first i.castSucc i.succ adjacent)
      (ih.symm ▸ second i.castSucc i.succ adjacent)

namespace BinaryClock

theorem run_unique (a b : Fin (time + 1) → Config Control Symbol n)
    (first : Run (fun q s instruction => allowed q s instruction = true) a)
    (second : Run (fun q s instruction => allowed q s instruction = true) b)
    (initial : a 0 = b 0) : a = b := by
  apply deterministic_run command a b _ _ initial
  · simpa only [allowed, decide_eq_true_eq] using first
  · simpa only [allowed, decide_eq_true_eq] using second

/-- Once the counter trace from blank tape is supplied, the square
acceptance question is exactly acceptance from its last tape. The first
track cannot feed a different word to the second machine. -/
theorem counter_track_language {R A : Type} [DecidableEq R] [DecidableEq A] [Fintype R] [Fintype A]
    (n : Nat) (second : R → A → Instruction R A → Bool) (start : R)
    (transfer : Symbol → A) (accepts : R → Bool)
    (code : TrackTile Control Symbol R A ≃ Fin (Fintype.card (TrackTile Control Symbol R A)))
    (counter : Fin (n + 1) → Config Control Symbol n)
    (trace : Run (fun q s a => allowed q s a = true) counter)
    (blank : counter 0 = startConfig (fun _ => .blank) .start) :
    FullTiling (trackInput allowed second (blankStartAcceptEnd .blank .start accepts)
      (copyAtBottom transfer start) code n).grid ↔
    ∃ up : Fin (n + 1) → Config R A n,
      Run (fun q s a => second q s a = true) up ∧
      up 0 = startConfig (transfer ∘ (counter (Fin.last n)).tape) start ∧
      accepts (up (Fin.last n)).control = true := by
  rw [track_input_iff_accepts]
  constructor
  · rintro ⟨other, up, forward, backward, initial, starts, accepts⟩
    have eq := run_unique other counter forward trace (initial.trans blank.symm)
    subst other
    exact ⟨up, backward, starts, accepts⟩
  · rintro ⟨up, backward, starts, accepts⟩
    exact ⟨counter, up, trace, backward, blank, starts, accepts⟩

/-- The square of side `elapsed number + 3` feeds the digits of
`number` to the fixed second machine and accepts exactly its bounded
accepting runs. -/
theorem counter_square_acceptance {R A : Type} [DecidableEq R] [DecidableEq A] [Fintype R] [Fintype A]
    (number : Nat) (second : R → A → Instruction R A → Bool) (start : R)
    (transfer : Symbol → A) (accepts : R → Bool)
    (code : TrackTile Control Symbol R A ≃ Fin (Fintype.card (TrackTile Control Symbol R A))) :
    let n := elapsed number
    FullTiling (trackInput allowed second (blankStartAcceptEnd .blank .start accepts)
      (copyAtBottom transfer start) code n).grid ↔
    ∃ up : Fin (n + 1) → Config R A n,
      Run (fun q s a => second q s a = true) up ∧
      up 0 = startConfig (fun i => transfer (tapeSymbol (digitsAfter number) i.val)) start ∧
      accepts (up (Fin.last n)).control = true := by
  dsimp only
  have room : number + 1 ≤ elapsed number :=
    (by omega : number + 1 ≤ 2 * number + 1).trans (elapsed_bounds number).1
  obtain ⟨counter, run, before, after⟩ := (actual_counter number room).to_tableau_run
  have language := counter_track_language (elapsed number) second start transfer accepts code counter run before
  rwa [after] at language

end BinaryClock
end NPOracle.GridTiling.TapeMachine
