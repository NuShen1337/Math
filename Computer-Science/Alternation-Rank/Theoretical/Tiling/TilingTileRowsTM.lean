import Theoretical.Tiling.TilingTileRowsTMModel
import Theoretical.Tiling.TilingTilePayloadTM
import Theoretical.Machines.Core.StackRunSize
import Theoretical.Machines.Core.StackSnapshotTM
import Theoretical.Machines.Core.StackClearTM
import Theoretical.Tiling.TilingTileAdvanceTM

namespace NPOracle.GridTiling.TilingTileRowsTM

open Turing StateTransition ThresholdEncoding

noncomputable section

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (x y : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step x (some y) n)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {x y z : Cfg} {p q : Nat} (a : RunsIn x y p) (b : RunsIn y z q) : RunsIn x z (p+q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q x y (some z) a b⟩

private theorem widen {x y : Cfg} {p q : Nat} (a : RunsIn x y p) (h : p ≤ q) : RunsIn x y q := by
  obtain ⟨a⟩ := a
  exact ⟨⟨a.toEvalsTo, a.steps_le_m.trans h⟩⟩

private theorem bank_mem (k : PayloadStack) : k ∈ bankSlots := by simp [bankSlots]

private theorem snapshot_injective : Function.Injective snapshotPhase.slot := by
  intro a b h
  cases a <;> cases b <;> simp_all [snapshotPhase, snapSlot]

private def snapFrame (s : Frame) (c : StackSnapshotTM.Cfg bankSlots TilingTilePayloadTM.Alphabet) : Frame :=
  { s with seed := fun k => c.stk (.source k), scratch := fun k => c.stk (.scratch k), work := fun k => c.stk (.target k) }

private theorem snapshot_image (s : Frame) (c : StackSnapshotTM.Cfg bankSlots TilingTilePayloadTM.Alphabet) :
    StackPhaseLink.image snapshotPhase (tapes s) c =
      ready (c.l.elim .enterPayload .snapshot) (.inl c.var) (snapFrame s c) := by
  have h := StackPhaseLink.place_agrees snapshotPhase snapshot_injective (tapes s) (tapes (snapFrame s c)) c.stk
    (fun k => by cases k <;> rfl) (fun k missing => by
      cases k with
      | seed k => exact False.elim (missing ⟨.source k, rfl⟩)
      | work k => exact False.elim (missing ⟨.target k, rfl⟩)
      | scratch k => exact False.elim (missing ⟨.scratch k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem enter_payload (s : Frame) :
    step (ready .enterPayload (.inl none) s) = some (ready (.payload (.legal .start)) (.inr (.inl payloadInitial)) s) := rfl

private theorem snapshot_run (s : Frame) (clean : s.work = fun _ => []) (scratch : s.scratch = fun _ => [])
    (seedBound : Nat) (hlen : ∀ k, (s.seed k).length ≤ seedBound) :
    RunsIn (ready (.snapshot (0,false)) (.inl none) s)
      (ready (.payload (.legal .start)) (.inr (.inl payloadInitial)) { s with work := s.seed })
      (bankSlots.length*(2*(seedBound+1))+1+1) := by
  let k : PayloadStack := .output
  have localRun := StackSnapshotTM.run_snapshot bankSlots (Finset.nodup_toList _) k k s.seed s.work seedBound hlen
  have run := StackPhaseLink.embed_run snapshotPhase snapshot_injective (fun _ => rfl) (tapes s)
    (StackSnapshotTM.instructions bankSlots) instructions (fun _ => rfl) localRun
  rw [snapshot_image, snapshot_image] at run
  have copied : StackSnapshotTM.targets bankSlots s.seed s.work = s.seed := by
    funext j
    simp only [StackSnapshotTM.targets, bank_mem, ite_true, clean, List.append_nil]
  change RunsIn (ready (.snapshot (0,false)) (.inl none) { s with scratch := fun _ => [] })
    (ready .enterPayload (.inl none) { s with scratch := fun _ => [], work := StackSnapshotTM.targets bankSlots s.seed s.work }) _ at run
  rw [copied, ← scratch] at run
  exact thenRun run (one (enter_payload _))

private theorem payload_injective : Function.Injective payloadPhase.slot := by
  intro x y h
  cases h
  rfl

private theorem payload_image (s : Frame) (c : TilingTilePayloadTM.Cfg) :
    StackPhaseLink.image payloadPhase (tapes s) c =
      ready (c.l.elim .drain .payload) (.inr (.inl c.var)) { s with work := c.stk } := by
  have h := StackPhaseLink.place_agrees payloadPhase payload_injective (tapes s) (tapes { s with work := c.stk }) c.stk
    (fun _ => rfl) (fun k missing => by
      cases k with
      | work k => exact False.elim (missing ⟨k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem payload_run {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w) (hs : readNat (words .side) = T.side)
    (hp : readNat (words .previous) = T.side-1) (hone : 0 < w → readNat (words .one) = 1)
    (s : Frame) (startBank : s.work = (TilingTilePayloadTM.start T tile words).stk) :
    ∃ last : TilingTilePayloadTM.Cfg,
      RunsIn (ready (.payload (.legal .start)) (.inr (.inl payloadInitial)) s)
        (ready .drain (.inr (.inl last.var)) { s with work := last.stk }) (TilingTilePayloadTM.timeBound T tile) ∧
      last.stk .output = (TilingTilePayloadTM.row T tile).marked ∧
      ∀ k, (last.stk k).length ≤ (s.work k).length +
        TilingTilePayloadTM.timeBound T tile * StackRunSize.machineBound TilingTilePayloadTM.machine := by
  obtain ⟨last, run, halted, out⟩ := TilingTilePayloadTM.run_tile_payload T tile words hlen hs hp hone
  change TilingTilePayloadTM.Cfg at last
  have stop : last.l = none := by
    obtain ⟨l, r, t⟩ := last
    cases l with | none => rfl | some l => cases halted
  have liftRun := StackPhaseLink.embed_run payloadPhase payload_injective (fun _ => rfl) (tapes s)
    TilingTilePayloadTM.instructions instructions (fun _ => rfl) run
  rw [payload_image, payload_image, stop, ← startBank] at liftRun
  have eq : { s with work := s.work } = s := by cases s; rfl
  rw [eq] at liftRun
  refine ⟨last, liftRun, out, fun k => ?_⟩
  rw [startBank]
  exact StackRunSize.length_after_run TilingTilePayloadTM.machine run k

private def setWorkOut (s : Frame) (xs : List (Option Bool)) : Frame :=
  {s with work := Function.update s.work .output xs}

private def drainReady (s : Frame) (r : Register) : Cfg := ready .drain r s
private def clearReady (s : Frame) : Cfg := ready (.clear 0) (clearPhase.save false) s

private theorem drain_token (s : Frame) (r : Register) (b : Option Bool) (xs : List (Option Bool)) :
    step (drainReady (setWorkOut s (b::xs)) r) =
      some (drainReady (setWorkOut { s with reversed := b :: s.reversed } xs) (savedToken none)) := by
  simp [step, drainReady, ready, setWorkOut, tapes, instructions, savedToken, token, jump, TM2.step, TM2.stepAux]
  funext k
  cases k with
  | work k => cases k <;> rfl
  | _ => rfl

private theorem drain_end (s : Frame) (r : Register) :
    step (drainReady (setWorkOut s []) r) = some (clearReady (setWorkOut s [])) := by
  simp [step, drainReady, clearReady, clearPhase, ready, setWorkOut, tapes, instructions, savedToken, token, jump,
    TM2.step, TM2.stepAux]

private theorem drain_run (s : Frame) (r : Register) (xs : List (Option Bool)) :
    RunsIn (drainReady (setWorkOut s xs) r)
      (clearReady (setWorkOut { s with reversed := xs.reverse ++ s.reversed } [])) (xs.length+1) := by
  induction xs generalizing s r with
  | nil => exact one (drain_end s r)
  | cons b xs ih =>
    have run := thenRun (one (drain_token s r b xs)) (ih { s with reversed := b :: s.reversed } (savedToken none))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length+1)] using run

private theorem drain_actual (s : Frame) (r : Register) :
    RunsIn (drainReady s r)
      (clearReady (setWorkOut { s with reversed := (s.work .output).reverse ++ s.reversed } []))
      ((s.work .output).length+1) := by
  have same : setWorkOut s (s.work .output) = s := by simp only [setWorkOut, Function.update_eq_self]
  simpa only [same] using drain_run s r (s.work .output)

private theorem clear_injective : Function.Injective clearPhase.slot := by intro x y h; cases h; rfl

private theorem clear_image (s : Frame) (c : StackClearTM.Cfg (Γ := TilingTilePayloadTM.Alphabet) bankSlots) :
    StackPhaseLink.image clearPhase (tapes s) c =
      ready (c.l.elim .enterAdvance .clear) (clearPhase.save c.var) { s with work := c.stk } := by
  have h := StackPhaseLink.place_agrees clearPhase clear_injective (tapes s) (tapes { s with work := c.stk }) c.stk
    (fun _ => rfl) (fun k missing => by
      cases k with
      | work k => exact False.elim (missing ⟨k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem clear_run (s : Frame) (bound : Nat) (hlen : ∀ k, (s.work k).length ≤ bound) :
    RunsIn (clearReady s) (ready .enterAdvance (clearPhase.save false) { s with work := fun _ => [] })
      (bankSlots.length*(bound+1)+1) := by
  let k : PayloadStack := .output
  have run := StackClearTM.run_clear bankSlots k k s.work bound hlen
  have lifted := StackPhaseLink.embed_run clearPhase clear_injective (fun _ => rfl) (tapes s)
    (StackClearTM.instructions bankSlots) instructions (fun _ => rfl) run
  let source : StackClearTM.Cfg (Γ := TilingTilePayloadTM.Alphabet) bankSlots := StackClearTM.ready bankSlots 0 s.work
  let dest : StackClearTM.Cfg (Γ := TilingTilePayloadTM.Alphabet) bankSlots := StackClearTM.final bankSlots s.work
  change RunsIn (StackPhaseLink.image clearPhase (tapes s) source) (StackPhaseLink.image clearPhase (tapes s) dest) _ at lifted
  rw [clear_image s source, clear_image s dest] at lifted
  have erased : StackClearTM.erased bankSlots s.work = fun _ => [] := by
    funext k
    simp only [StackClearTM.erased, bank_mem, ite_true]
  change RunsIn (clearReady s) (ready .enterAdvance (clearPhase.save false) { s with work := StackClearTM.erased bankSlots s.work }) _ at lifted
  rw [erased] at lifted
  exact lifted

private theorem advance_injective : Function.Injective advancePhase.slot := by
  intro a b h
  cases a <;> cases b <;> simp_all [advancePhase, advanceSlot]

private def advanceFrame (s : Frame) (c : TilingTileAdvanceTM.Cfg) : Frame :=
  { s with seed := fun k => c.stk (.seed k), remaining := c.stk .remaining, untilCorner := c.stk .untilCorner }

private theorem advance_image (s : Frame) (c : TilingTileAdvanceTM.Cfg) :
    StackPhaseLink.image advancePhase (tapes s) c =
      ready (c.l.elim .afterAdvance (fun _ => .advance)) (advancePhase.save c.var) (advanceFrame s c) := by
  have h := StackPhaseLink.place_agrees advancePhase advance_injective (tapes s) (tapes (advanceFrame s c)) c.stk
    (fun k => by cases k <;> rfl) (fun k missing => by
      cases k with
      | seed k => exact False.elim (missing ⟨.seed k, rfl⟩)
      | remaining => exact False.elim (missing ⟨.remaining, rfl⟩)
      | untilCorner => exact False.elim (missing ⟨.untilCorner, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def loopFrame {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool)
    (previous : List (Option Bool)) : Frame := { startFrame T tile words with reversed := previous }

private def loopReady (s : Frame) : Cfg := ready (.snapshot (0,false)) (.inl none) s

private def finishReady (s : Frame) : Cfg := ready .finish (savedToken none) s

private theorem enter_advance (s : Frame) :
    step (ready .enterAdvance (clearPhase.save false) s) = some (ready .advance (advancePhase.save {}) s) := rfl

private theorem exit_advance (s : Frame) (r : TilingTileAdvanceTM.Register) :
    step (ready .afterAdvance (advancePhase.save r) s) =
      some (if r.advanced then loopReady s else finishReady s) := by
  obtain ⟨b, c, d⟩ := r
  cases b <;> rfl

private theorem advance_next {w d : Nat} (T : Instance w d) (tile : Fin d) (h : tile.val+1 < d)
    (words : TilingLegalTM.Bound → List Bool) (previous : List (Option Bool)) :
    RunsIn (ready .enterAdvance (clearPhase.save false) (loopFrame T tile words previous))
      (loopReady (loopFrame T ⟨tile.val+1, h⟩ words previous)) 3 := by
  let s := loopFrame T tile words previous
  let z := loopFrame T ⟨tile.val+1,h⟩ words previous
  let r : TilingTileAdvanceTM.Register :=
    { advanced := true, counted := tile.val < T.cornerTile.val, corner := tile.val+1 == T.cornerTile.val }
  have run := StackPhaseLink.embed_step advancePhase advance_injective (fun _ => rfl) (tapes s)
    TilingTileAdvanceTM.instructions instructions (fun _ => rfl) (TilingTileAdvanceTM.step_next_tile T tile h words)
  rw [advance_image, advance_image] at run
  change step (ready .advance (advancePhase.save {}) s) = some (ready .afterAdvance (advancePhase.save r) z) at run
  have after : step (ready .afterAdvance (advancePhase.save r) z) = some (loopReady z) := exit_advance z r
  exact thenRun (thenRun (one (enter_advance s)) (one run)) (one after)

private theorem advance_final {w d : Nat} (T : Instance w d) (tile : Fin d) (h : tile.val+1 = d)
    (words : TilingLegalTM.Bound → List Bool) (previous : List (Option Bool)) :
    RunsIn (ready .enterAdvance (clearPhase.save false) (loopFrame T tile words previous))
      (finishReady (loopFrame T tile words previous)) 3 := by
  let s := loopFrame T tile words previous
  have run := StackPhaseLink.embed_step advancePhase advance_injective (fun _ => rfl) (tapes s)
    TilingTileAdvanceTM.instructions instructions (fun _ => rfl) (TilingTileAdvanceTM.step_final_tile T tile h words)
  rw [advance_image, advance_image] at run
  have empty : d-tile.val-1 = 0 := by omega
  have remaining : s.remaining = [] := by simp [s, loopFrame, startFrame, empty]
  let z := { s with remaining := [] }
  change step (ready .advance (advancePhase.save {}) s) = some (ready .afterAdvance (advancePhase.save {}) z) at run
  have eq : z = s := by unfold z; rw [← remaining]
  rw [eq] at run
  have after : step (ready .afterAdvance (advancePhase.save {}) s) = some (finishReady s) := exit_advance s {}
  exact thenRun (thenRun (one (enter_advance s)) (one run)) (one after)

private theorem finish_token (s : Frame) (b : Option Bool) (xs out : List (Option Bool)) :
    step (finishReady { s with reversed := b :: xs, output := out }) =
      some (finishReady { s with reversed := xs, output := b :: out }) := by
  simp [step, finishReady, ready, tapes, instructions, token, savedToken, jump, TM2.step, TM2.stepAux]
  funext k
  cases k <;> rfl

private theorem finish_end (s : Frame) :
    step (finishReady { s with reversed := [] }) =
      some ⟨none, savedToken none, tapes { s with reversed := [] }⟩ := by
  simp [step, finishReady, ready, tapes, instructions, token, savedToken, jump, TM2.step, TM2.stepAux]

private theorem finish_run (s : Frame) (xs out : List (Option Bool)) :
    RunsIn (finishReady { s with reversed := xs, output := out })
      ⟨none, savedToken none, tapes { s with reversed := [], output := xs.reverse ++ out }⟩ (xs.length+1) := by
  induction xs generalizing out with
  | nil => exact one (finish_end { s with output := out })
  | cons b xs ih =>
    have t := thenRun (one (finish_token s b xs out)) (ih (b :: out))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length+1)] using t

private def beforeAdvanceClock (seedBound tileClock : Nat) : Nat :=
  (bankSlots.length*(2*(seedBound+1))+1+1) + tileClock + (workBound seedBound tileClock+1) +
    (bankSlots.length*(workBound seedBound tileClock+1)+1)

private theorem before_advance {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w) (hs : readNat (words .side) = T.side)
    (hp : readNat (words .previous) = T.side-1) (hone : 0 < w → readNat (words .one) = 1)
    (previous : List (Option Bool)) (seedBound tileClock : Nat)
    (fits : ∀ k, ((TilingTilePayloadTM.start T tile words).stk k).length ≤ seedBound)
    (tick : TilingTilePayloadTM.timeBound T tile ≤ tileClock) :
    RunsIn (loopReady (loopFrame T tile words previous))
      (ready .enterAdvance (clearPhase.save false)
        (loopFrame T tile words ((TilingTilePayloadTM.row T tile).marked.reverse ++ previous)))
      (beforeAdvanceClock seedBound tileClock) := by
  let s := loopFrame T tile words previous
  let r := TilingTilePayloadTM.row T tile
  have a := snapshot_run s rfl rfl seedBound fits
  obtain ⟨last, b, out, bSize⟩ := payload_run T tile words hlen hs hp hone { s with work := s.seed } rfl
  let computed := { s with work := last.stk }
  have sizes (k : PayloadStack) : (computed.work k).length ≤ workBound seedBound tileClock :=
    (bSize k).trans (Nat.add_le_add (fits k) (Nat.mul_le_mul_right _ tick))
  have c := drain_actual computed (.inr (.inl last.var))
  have rowOut : computed.work .output = r.marked := out
  rw [rowOut] at c
  let drained := setWorkOut { computed with reversed := r.marked.reverse ++ previous } []
  have drainedSizes (k : PayloadStack) : (drained.work k).length ≤ workBound seedBound tileClock := by
    by_cases hk : k = .output
    · subst k
      simp only [drained, setWorkOut, Function.update_self, List.length_nil, Nat.zero_le]
    · simpa only [drained, setWorkOut, Function.update_of_ne hk] using sizes k
  have e := clear_run drained (workBound seedBound tileClock) drainedSizes
  have hc : RunsIn (drainReady computed (.inr (.inl last.var))) (clearReady drained) (workBound seedBound tileClock+1) :=
    widen c (Nat.succ_le_succ (rowOut ▸ sizes .output))
  exact thenRun (thenRun (thenRun a (widen b tick)) hc) e

private theorem rowsFrom_cons {w d : Nat} (T : Instance w d) (tile : Fin d) :
    rowsFrom T tile.val = (TilingTilePayloadTM.row T tile).marked ++ rowsFrom T (tile.val+1) := by
  have idx : tile.val < (List.finRange d).length := by simpa only [List.length_finRange] using tile.isLt
  have head : (List.finRange d)[tile.val] = tile := by apply Fin.ext; simp
  simp only [rowsFrom, List.drop_eq_getElem_cons idx, List.flatMap_cons, head]

private theorem rowsFrom_end {w d : Nat} (T : Instance w d) : rowsFrom T d = [] := by
  have h : (List.finRange d).drop d = [] := by simp
  simp only [rowsFrom, h, List.flatMap_nil]

theorem rowsFrom_zero {w d : Nat} (T : Instance w d) :
    rowsFrom T 0 = (TilingRecordFrameTM.formulaRows T).flatMap TilingRecordFrameTM.Row.marked := by
  simp only [rowsFrom, TilingRecordFrameTM.formulaRows, List.drop_zero, List.flatMap_map]
  rfl

private theorem reversed_rows {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w) (hs : readNat (words .side) = T.side)
    (hp : readNat (words .previous) = T.side-1) (hone : 0 < w → readNat (words .one) = 1)
    (previous : List (Option Bool)) (seedBound tileClock : Nat)
    (fits : ∀ (tile : Fin d) k, ((TilingTilePayloadTM.start T tile words).stk k).length ≤ seedBound)
    (tick : ∀ (tile : Fin d), TilingTilePayloadTM.timeBound T tile ≤ tileClock) :
    ∃ s : Frame, RunsIn (loopReady (loopFrame T tile words previous)) (finishReady s)
        ((d-tile.val)*cycleBound seedBound tileClock (workBound seedBound tileClock)) ∧
      s.reversed = (rowsFrom T tile.val).reverse ++ previous ∧ s.output = [] := by
  let row := (TilingTilePayloadTM.row T tile).marked
  let clock := cycleBound seedBound tileClock (workBound seedBound tileClock)
  have head := before_advance T tile words hlen hs hp hone previous seedBound tileClock (fits tile) (tick tile)
  by_cases grows : tile.val+1 < d
  · let next : Fin d := ⟨tile.val+1,grows⟩
    have oneRow : RunsIn _ (loopReady (loopFrame T next words (row.reverse ++ previous))) clock :=
      thenRun head (advance_next T tile grows words (row.reverse ++ previous))
    obtain ⟨last, later, rev, out⟩ := reversed_rows T next words hlen hs hp hone (row.reverse ++ previous) seedBound tileClock fits tick
    have clock_eq : clock + (d-next.val)*clock = (d-tile.val)*clock := by
      rw [show d-tile.val = 1+(d-next.val) by dsimp [next]; omega, Nat.add_mul, Nat.one_mul]
    have run := thenRun oneRow later
    change RunsIn _ (finishReady last) (clock + (d-next.val)*clock) at run
    rw [clock_eq] at run
    refine ⟨last, run, ?_, out⟩
    rw [rev, rowsFrom_cons T tile, List.reverse_append, List.append_assoc]
  · have done : tile.val+1 = d := by have := tile.isLt; omega
    have clock_eq : (d-tile.val)*clock = clock := by rw [show d-tile.val = 1 by omega, Nat.one_mul]
    have run : RunsIn _ (finishReady (loopFrame T tile words (row.reverse ++ previous))) clock :=
      thenRun head (advance_final T tile done words (row.reverse ++ previous))
    rw [← clock_eq] at run
    refine ⟨_, run, ?_, rfl⟩
    rw [rowsFrom_cons T tile, done, rowsFrom_end, List.append_nil]
    rfl
termination_by d-tile.val

/-- Run the finite controller from the first tile's prepared template. The
work tapes are reused at each row. The emitted rows appear in the original
order and include the separators for the formula-framing phase. -/
theorem run_tile_rows {w d : Nat} (T : Instance w d) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w) (hs : readNat (words .side) = T.side)
    (hp : readNat (words .previous) = T.side-1) (hone : 0 < w → readNat (words .one) = 1)
    (seedBound tileClock : Nat)
    (fits : ∀ (tile : Fin d) k, ((TilingTilePayloadTM.start T tile words).stk k).length ≤ seedBound)
    (tick : ∀ (tile : Fin d), TilingTilePayloadTM.timeBound T tile ≤ tileClock) :
    ∃ stopped, Nonempty (EvalsToInTime machine.step (start T (firstTile T) words) (some stopped)
          (d*cycleBound seedBound tileClock (workBound seedBound tileClock)+((rowsFrom T 0).length+1))) ∧
      machine.step stopped = none ∧ stopped.stk .output = rowsFrom T 0 := by
  obtain ⟨s, startRun, rev, out⟩ := reversed_rows T (firstTile T) words hlen hs hp hone [] seedBound tileClock fits tick
  have rev₀ : s.reversed = (rowsFrom T 0).reverse := by simpa only [firstTile, List.append_nil] using rev
  have startFinish : finishReady s = finishReady { s with reversed := (rowsFrom T 0).reverse, output := [] } := by
    rw [← rev₀, ← out]
  rw [startFinish] at startRun
  have f := finish_run s (rowsFrom T 0).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at f
  have run := thenRun startRun f
  let last : Cfg := ⟨none, savedToken none, tapes { s with reversed := [], output := rowsFrom T 0 }⟩
  refine ⟨last, ?_, rfl, rfl⟩
  change RunsIn (start T (firstTile T) words) _ _
  simpa only [firstTile, Nat.sub_zero, loopReady, loopFrame, start, startFrame, last] using run

end

end NPOracle.GridTiling.TilingTileRowsTM
