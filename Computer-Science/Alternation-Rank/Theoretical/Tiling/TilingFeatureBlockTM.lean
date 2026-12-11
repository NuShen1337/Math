import Theoretical.Tiling.TilingFeatureBlockTMModel
import Theoretical.Tiling.TilingFeatureMarkerTM
import Theoretical.Tiling.TilingKeyRowTM

namespace NPOracle.GridTiling.TilingFeatureBlockTM

open Turing StateTransition ThresholdEncoding

private abbrev step (m : Matching) : Cfg → Option Cfg := TM2.step (instructions m)
private abbrev RunsIn (m : Matching) (x y : Cfg) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime (step m) x (some y) n)

private theorem one {m : Matching} {x y : Cfg} (h : step m x = some y) : RunsIn m x y 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {m : Matching} {x y z : Cfg} {p q : Nat}
    (a : RunsIn m x y p) (b : RunsIn m y z q) : RunsIn m x z (p+q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (step m) p q x y (some z) a b⟩

private theorem widen {m : Matching} {x y : Cfg} {p q : Nat} (a : RunsIn m x y p) (b : p ≤ q) : RunsIn m x y q := by
  obtain ⟨a⟩ := a
  exact ⟨⟨a.toEvalsTo, a.steps_le_m.trans b⟩⟩

private theorem presence_injective : Function.Injective presencePhase.slot := by intro x y h; cases h; rfl

private theorem image_presence (s : Frame) (c : TilingFeatureMarkerTM.Cfg) :
    StackPhaseLink.image presencePhase (tapes s) c =
      ⟨some (c.l.elim (.drain .presence) Label.presence), .inl c.var, tapes { s with presence := c }⟩ := by
  have h := StackPhaseLink.place_agrees presencePhase presence_injective (tapes s) (tapes { s with presence := c })
    c.stk (fun _ => rfl) (fun k missing => by
      cases k with
      | presence k => exact False.elim (missing ⟨k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem row_injective (col : Bool) : Function.Injective (rowPhase col).slot := by
  intro x y h
  cases h
  rfl

private def setRow (s : Frame) (col : Bool) (c : TilingKeyRowTM.Cfg) : Frame :=
  { s with rows := Function.update s.rows col c }

private theorem image_row (s : Frame) (col : Bool) (c : TilingKeyRowTM.Cfg) :
    StackPhaseLink.image (rowPhase col) (tapes s) c =
      ⟨some (c.l.elim (.drain (.row col)) (.row col)), .inr (.inl c.var), tapes (setRow s col c)⟩ := by
  have h := StackPhaseLink.place_agrees (rowPhase col) (row_injective col) (tapes s)
    (tapes (setRow s col c)) c.stk (fun k => by
      simp only [rowPhase, tapes, setRow, Function.update_self]
      rfl) (fun k missing => by
      cases k with
      | row j k =>
        have neq : j ≠ col := fun e => missing ⟨k, by rw [e]; rfl⟩
        simp [tapes, setRow, Function.update_of_ne neq]
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def bytes (s : Frame) : Group → List Bool
  | .presence => s.presence.stk (.agreement (.splice .output))
  | .row col => (s.rows col).stk .output

private def setBytes (s : Frame) (xs : List Bool) : Group → Frame
  | .presence =>
    { s with presence := { s.presence with stk := Function.update s.presence.stk (.agreement (.splice .output)) xs } }
  | .row col => setRow s col { s.rows col with stk := Function.update (s.rows col).stk .output xs }

private theorem bytes_self (s : Frame) (g : Group) : setBytes s (bytes s g) g = s := by
  cases g <;> cases s <;> simp [setBytes, bytes, setRow]

private def rowEntry (col : Bool) (s : Frame) : Cfg :=
  ⟨some (.row col .next), .inr (.inl TilingKeyRowTM.clearRegister), tapes s⟩

private def finishEntry (s : Frame) : Cfg := ⟨some .finish, .inr (.inr none), tapes s⟩

private def afterDrain (s : Frame) : Group → Cfg
  | .presence => rowEntry false s
  | .row false => rowEntry true s
  | .row true => finishEntry s

private def drainEntry (g : Group) (s : Frame) (r : Register) : Cfg := ⟨some (.drain g), r, tapes s⟩

local macro "feature_step" : tactic =>
  `(tactic| simp [step, drainEntry, afterDrain, rowEntry, finishEntry, tapes, setBytes, setRow,
    instructions, drain, Group.next, enterRow, readBit, savedBit, TM2.step, TM2.stepAux, Function.update] <;>
    funext k <;> cases k with
    | presence k =>
      cases k with
      | agreement k => cases k with | splice k => cases k <;> rfl | _ => rfl
      | _ => rfl
    | _ => rfl)

private theorem drain_bit (m : Matching) (g : Group) (s : Frame) (r : Register) (b : Bool) (xs : List Bool) :
    step m (drainEntry g (setBytes s (b::xs) g) r) =
      some (drainEntry g (setBytes { s with reversed := b :: s.reversed } xs g) (.inr (.inr none))) := by
  cases g with
  | presence => feature_step
  | row col =>
    cases col <;> simp [step, drainEntry, tapes, setBytes, setRow, instructions, drain, readBit, savedBit,
      TM2.step, TM2.stepAux, Function.update_self] <;> funext k <;> cases k with
      | row col k => cases col <;> cases k <;> rfl
      | _ => rfl

private theorem drain_end (m : Matching) (g : Group) (s : Frame) (r : Register) :
    step m (drainEntry g (setBytes s [] g) r) = some (afterDrain (setBytes s [] g) g) := by
  cases g with
  | presence => feature_step
  | row col =>
    cases col <;> simp [step, drainEntry, afterDrain, rowEntry, finishEntry, tapes, setBytes, setRow, instructions,
      drain, Group.next, enterRow, readBit, savedBit, TM2.step, TM2.stepAux, Function.update_self]

private theorem drain_run (m : Matching) (g : Group) (s : Frame) (r : Register) (xs : List Bool) :
    RunsIn m (drainEntry g (setBytes s xs g) r)
      (afterDrain (setBytes { s with reversed := xs.reverse ++ s.reversed } [] g) g) (xs.length+1) := by
  induction xs generalizing s r with
  | nil => exact one (drain_end m g s r)
  | cons b xs ih =>
    have h := thenRun (one (drain_bit m g s r b xs)) (ih { s with reversed := b :: s.reversed } (.inr (.inr none)))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length+1)] using h

private theorem drain_actual (m : Matching) (g : Group) (s : Frame) (r : Register) :
    RunsIn m (drainEntry g s r)
      (afterDrain (setBytes { s with reversed := (bytes s g).reverse ++ s.reversed } [] g) g) ((bytes s g).length+1) := by
  simpa only [bytes_self] using drain_run m g s r (bytes s g)

private def presenceBits {w d : Nat} (T : Instance w d) (m : Matching) : List Bool :=
  TilingFormulaEncoding.featureTests T (TilingFeatureMarkerTM.slot w d (.presence m))

private def rowBits {w d : Nat} (T : Instance w d) (m : Matching) (col : Bool) : List Bool :=
  (List.finRange w).flatMap fun j => TilingFormulaEncoding.featureTests T (TilingKeyTestTM.slot d m col j)

private theorem presence_run {w d : Nat} (T : Instance w d) (m : Matching)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) (s : Frame)
    (init : s.presence = TilingFeatureMarkerTM.start (.presence m) w (TilingFeatureMarkerTM.slotWire w d (.presence m)) words) :
    ∃ z, RunsIn m ⟨some (main m), .inl presenceRegister, tapes s⟩ (rowEntry false z)
        (TilingFeatureMarkerTM.timeBound w (TilingFeatureMarkerTM.slotWire w d (.presence m)) +
          ((presenceBits T m).length+1)) ∧
      z.rows = s.rows ∧ z.output = s.output ∧ z.reversed = (presenceBits T m).reverse ++ s.reversed := by
  obtain ⟨c, run, halt, out⟩ := TilingFeatureMarkerTM.run_encoded_marker T (.presence m) words hlen hs hp hone
  change TilingFeatureMarkerTM.Cfg at c
  have stop : c.l = none := by
    obtain ⟨l, r, t⟩ := c
    cases l with | none => rfl | some l => cases halt
  have a := StackPhaseLink.embed_run presencePhase presence_injective (fun _ => rfl)
    (tapes s) TilingFeatureMarkerTM.instructions (instructions m) (fun _ => rfl) run
  rw [image_presence, image_presence, stop] at a
  let p := TilingFeatureMarkerTM.start (.presence m) w (TilingFeatureMarkerTM.slotWire w d (.presence m)) words
  have entry : tapes { s with presence := p } = tapes s := by rw [show p = s.presence from init.symm]
  rw [entry] at a
  let f := { s with presence := c }
  have b := drain_actual m .presence f (.inl c.var)
  rw [show bytes f .presence = presenceBits T m from out] at b
  exact ⟨_, thenRun a b, rfl, rfl, rfl⟩

private theorem row_run {w d : Nat} (T : Instance w d) (m : Matching) (col : Bool)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) (s : Frame)
    (entry : s.rows col = TilingKeyRowTM.start w (TilingKeyRowTM.firstKeyWire w m col) words) :
    ∃ z, RunsIn m (rowEntry col s) (afterDrain z (.row col))
        (TilingKeyRowTM.timeBound w (TilingKeyRowTM.firstKeyWire w m col) + ((rowBits T m col).length+1)) ∧
      (∀ j, j ≠ col → z.rows j = s.rows j) ∧
      z.output = s.output ∧ z.reversed = (rowBits T m col).reverse ++ s.reversed := by
  obtain ⟨c, run, halted, out⟩ := TilingKeyRowTM.run_encoded_key_row T m col words hlen hs hp hone
  change TilingKeyRowTM.Cfg at c
  have stop : c.l = none := by
    obtain ⟨l, r, t⟩ := c
    cases l with | none => rfl | some l => cases halted
  have a := StackPhaseLink.embed_run (rowPhase col) (row_injective col) (fun _ => rfl)
    (tapes s) (TilingKeyRowTM.instructions m col) (instructions m) (fun _ => rfl) run
  rw [image_row, image_row, stop] at a
  have layout : tapes (setRow s col (TilingKeyRowTM.start w (TilingKeyRowTM.firstKeyWire w m col) words)) =
      tapes s := by
    rw [← entry]
    cases s
    simp [setRow]
  rw [layout] at a
  let f := setRow s col c
  have b := drain_actual m (.row col) f (.inr (.inl c.var))
  have bytes_eq : bytes f (.row col) = rowBits T m col := by
    change (Function.update s.rows col c col).stk .output = _
    rw [Function.update_self]
    exact out
  rw [bytes_eq] at b
  refine ⟨_, thenRun a b, ?_, rfl, rfl⟩
  intro j hj
  simp [setBytes, setRow, f, Function.update_of_ne hj]

private theorem finish_bit (m : Matching) (s : Frame) (b : Bool) (xs out : List Bool) :
    step m (finishEntry { s with reversed := b :: xs, output := out }) =
      some (finishEntry { s with reversed := xs, output := b :: out }) := by feature_step

private theorem finish_end (m : Matching) (s : Frame) :
    step m (finishEntry { s with reversed := [] }) =
      some ⟨none, .inr (.inr none), tapes { s with reversed := [] }⟩ := by feature_step

private theorem finish_run (m : Matching) (s : Frame) (xs out : List Bool) :
    RunsIn m (finishEntry { s with reversed := xs, output := out })
      ⟨none, .inr (.inr none), tapes { s with reversed := [], output := xs.reverse ++ out }⟩ (xs.length+1) := by
  induction xs generalizing out with
  | nil => exact one (finish_end m { s with output := out })
  | cons b xs ih =>
    have h := thenRun (one (finish_bit m s b xs out)) (ih (b :: out))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length+1)] using h

/-- Generate the presence test and every key-address test of one matching.
The two coordinate loops and final output assembly run on the same finite
machine. -/
theorem run_feature_block {w d : Nat} (T : Instance w d) (m : Matching) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    ∃ last, Nonempty (EvalsToInTime (machine m).step (start m w d words) (some last)
        (timeBound m w d (matchingPayload T m).length)) ∧ (machine m).step last = none ∧
      last.stk .output = matchingPayload T m := by
  let src (col : Bool) := TilingKeyRowTM.start w (TilingKeyRowTM.firstKeyWire w m col) words
  let s : Frame := ⟨TilingFeatureMarkerTM.start (.presence m) w (TilingFeatureMarkerTM.slotWire w d (.presence m)) words,
    src, [], []⟩
  obtain ⟨z₀, a, rows₀, out₀, rev₀⟩ := presence_run T m words hlen hs hp hone s rfl
  have row₀ (col : Bool) : z₀.rows col = src col := congrFun rows₀ col
  obtain ⟨z₁, b, rows₁, out₁, rev₁⟩ := row_run T m false words hlen hs hp hone z₀ (row₀ false)
  obtain ⟨z₂, c, _, out₂, rev₂⟩ := row_run T m true words hlen hs hp hone z₁ ((rows₁ true (by decide)).trans (row₀ true))
  have reverse : z₂.reversed = (matchingPayload T m).reverse := by
    rw [rev₂, rev₁, rev₀]
    simp [matchingPayload, presenceBits, rowBits, s, List.reverse_append, List.append_assoc]
  have empty : z₂.output = [] := by rw [out₂, out₁, out₀]
  have run := thenRun a (thenRun b c)
  change RunsIn m (start m w d words) (finishEntry z₂) _ at run
  have fin : finishEntry z₂ = finishEntry { z₂ with reversed := (matchingPayload T m).reverse, output := [] } := by
    rw [← reverse, ← empty]
  rw [fin] at run
  have flush := finish_run m z₂ (matchingPayload T m).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at flush
  refine ⟨_, widen (thenRun run flush) ?_, rfl, rfl⟩
  simp only [timeBound, matchingPayload, presenceBits, rowBits, List.length_append]
  omega

end NPOracle.GridTiling.TilingFeatureBlockTM
