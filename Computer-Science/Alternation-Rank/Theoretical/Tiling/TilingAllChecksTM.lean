import Theoretical.Tiling.TilingAllChecksTMModel
import Theoretical.Tiling.TilingIdentityChecksTM
import Theoretical.Tiling.TilingMatchingBlockTM
import Theoretical.Tiling.TilingCheckOrder

namespace NPOracle.GridTiling.TilingAllChecksTM

open Turing StateTransition ThresholdEncoding

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (x y : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step x (some y) n)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {x y z : Cfg} {p q : Nat} (a : RunsIn x y p) (b : RunsIn y z q) :
    RunsIn x z (p + q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q x y (some z) a b⟩

private theorem widen {x y : Cfg} {p q : Nat} (a : RunsIn x y p) (b : p ≤ q) : RunsIn x y q := by
  obtain ⟨a⟩ := a
  exact ⟨⟨a.toEvalsTo, a.steps_le_m.trans b⟩⟩

private theorem identity_injective : Function.Injective identityPhase.slot := by intro x y h; cases h; rfl

private theorem image_identity (s : TapesFrame) (c : TilingIdentityChecksTM.Cfg) :
    StackPhaseLink.image identityPhase (tapes s) c =
      ⟨some (c.l.elim (.drain .identity) Label.identity), .inl c.var, tapes { s with identity := c }⟩ := by
  have h := StackPhaseLink.place_agrees identityPhase identity_injective (tapes s) (tapes { s with identity := c })
    c.stk (fun _ => rfl) (fun k missing => by
      cases k with
      | identity k => exact False.elim (missing ⟨k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem matching_injective (m : Matching) : Function.Injective (matchingPhase m).slot := by
  intro x y h
  cases h
  rfl

private def setMatching (s : TapesFrame) (m : Matching) (c : TilingMatchingBlockTM.Cfg) : TapesFrame :=
  { s with matching := Function.update s.matching m c }

private theorem image_matching (s : TapesFrame) (m : Matching) (c : TilingMatchingBlockTM.Cfg) :
    StackPhaseLink.image (matchingPhase m) (tapes s) c =
      ⟨some (c.l.elim (.drain (.matching m)) (.matching m)), .inr (.inl c.var), tapes (setMatching s m c)⟩ := by
  have h := StackPhaseLink.place_agrees (matchingPhase m) (matching_injective m) (tapes s)
    (tapes (setMatching s m c)) c.stk (fun k => by
      simp only [matchingPhase, tapes, setMatching, Function.update_self]
      rfl) (fun k missing => by
      cases k with
      | matching m' k =>
        have neq : m' ≠ m := fun eq => missing ⟨k, by rw [eq]; rfl⟩
        simp [tapes, setMatching, Function.update_of_ne neq]
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def bytes (s : TapesFrame) : Group → List Bool
  | .identity => s.identity.stk (.stream .output)
  | .matching m => (s.matching m).stk (.checks (.stream .output))

private def setBytes (s : TapesFrame) (xs : List Bool) : Group → TapesFrame
  | .identity => { s with
      identity := { s.identity with stk := Function.update s.identity.stk (.stream .output) xs } }
  | .matching m =>
    setMatching s m { s.matching m with stk := Function.update (s.matching m).stk (.checks (.stream .output)) xs }

private theorem bytes_self (s : TapesFrame) (g : Group) : setBytes s (bytes s g) g = s := by
  cases g <;> cases s <;> simp [setBytes, bytes, setMatching]

private def matchEntry (m : Matching) (s : TapesFrame) : Cfg :=
  ⟨some (.matching m (.edge m false (.head ⟨m, false⟩))), .inr (.inl (.inl none)), tapes s⟩

private def finishEntry (s : TapesFrame) : Cfg :=
  ⟨some .finish, .inr (.inr none), tapes s⟩

private def afterDrain (s : TapesFrame) : Group → Cfg
  | .identity => matchEntry (false, false) s
  | .matching (false, false) => matchEntry (false, true) s
  | .matching (false, true) => matchEntry (true, false) s
  | .matching (true, false) => matchEntry (true, true) s
  | .matching (true, true) => finishEntry s

private def drainEntry (g : Group) (s : TapesFrame) (r : Register) : Cfg :=
  ⟨some (.drain g), r, tapes s⟩

local macro "all_check_step" : tactic =>
  `(tactic| simp [step, drainEntry, afterDrain, matchEntry, finishEntry, tapes, setBytes, setMatching,
    instructions, drain, Group.next, enterMatching, readBit, savedBit, TM2.step, TM2.stepAux, Function.update] <;>
    funext k <;> cases k with
    | identity k => cases k with | stream k => cases k <;> rfl | _ => rfl
    | _ => rfl)

private theorem drain_bit (g : Group) (s : TapesFrame) (r : Register) (b : Bool) (xs : List Bool) :
    step (drainEntry g (setBytes s (b::xs) g) r) =
      some (drainEntry g (setBytes { s with reversed := b :: s.reversed } xs g) (.inr (.inr none))) := by
  cases g with
  | identity => all_check_step
  | matching m =>
    simp [step, drainEntry, tapes, setBytes, setMatching, instructions, drain, readBit, savedBit,
      TM2.step, TM2.stepAux, Function.update_self]
    funext k
    cases k with
    | matching m' k =>
      by_cases he : m' = m
      · subst m'
        by_cases hk : k = .checks (.stream .output)
        · subst k
          simp [tapes]
        · have hn : Stack.matching m k ≠ Stack.matching m (.checks (.stream .output)) :=
            fun eq => hk (Stack.matching.inj eq).2
          simp [tapes, Function.update_of_ne hn, Function.update_of_ne hk]
      · have hn : Stack.matching m' k ≠ Stack.matching m (.checks (.stream .output)) :=
          fun eq => he (Stack.matching.inj eq).1
        simp [tapes, Function.update_of_ne he, Function.update_of_ne hn]
    | _ => rfl

private theorem drain_end (g : Group) (s : TapesFrame) (r : Register) :
    step (drainEntry g (setBytes s [] g) r) = some (afterDrain (setBytes s [] g) g) := by
  cases g with
  | identity => all_check_step
  | matching m =>
    obtain ⟨a, b⟩ := m
    cases a <;> cases b <;>
      simp [step, drainEntry, afterDrain, matchEntry, finishEntry, tapes, setBytes, setMatching, instructions,
        drain, Group.next, enterMatching, readBit, savedBit, TM2.step, TM2.stepAux, Function.update_self]

private theorem drain_run (g : Group) (s : TapesFrame) (r : Register) (xs : List Bool) :
    RunsIn (drainEntry g (setBytes s xs g) r)
      (afterDrain (setBytes { s with reversed := xs.reverse ++ s.reversed } [] g) g) (xs.length+1) := by
  induction xs generalizing s r with
  | nil => exact one (drain_end g s r)
  | cons b xs ih =>
    have h := thenRun (one (drain_bit g s r b xs)) (ih { s with reversed := b :: s.reversed } (.inr (.inr none)))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length+1)] using h

private theorem drain_actual (g : Group) (s : TapesFrame) (r : Register) :
    RunsIn (drainEntry g s r)
      (afterDrain (setBytes { s with reversed := (bytes s g).reverse ++ s.reversed } [] g) g) ((bytes s g).length+1) := by
  simpa only [bytes_self] using drain_run g s r (bytes s g)

private def identityBits {w d : Nat} (T : Instance w d) (tile : Fin d) : List Bool :=
  (List.finRange d).flatMap (fun j => TilingFormulaEncoding.checkTests T tile (identitySlot w d j))

private def matchingBits {w d : Nat} (T : Instance w d) (tile : Fin d) (m : Matching) : List Bool :=
  (List.finRange (d*d)).flatMap (fun j =>
    TilingFormulaEncoding.checkTests T tile (TilingCheckStreamTM.pairSlot w d m j))

private theorem identity_run {w d : Nat} (T : Instance w d) (tile : Fin d) (s : TapesFrame)
    (hs : s.identity = TilingIdentityChecksTM.start tile.val (d-tile.val-1) (TilingIdentityChecksTM.initialWire w)) :
    ∃ z, RunsIn ⟨some (.identity (.flags (.emit .after))), .inl (.inr (some false)), tapes s⟩
        (matchEntry (false,false) z) (TilingIdentityChecksTM.timeBound d (TilingIdentityChecksTM.initialWire w) +
          ((identityBits T tile).length+1)) ∧
      z.matching = s.matching ∧ z.output = s.output ∧ z.reversed = (identityBits T tile).reverse ++ s.reversed := by
  obtain ⟨c, run, halt, out⟩ := TilingIdentityChecksTM.run_identity_checks T tile
  change TilingIdentityChecksTM.Cfg at c
  have stop : c.l = none := by
    obtain ⟨l, r, t⟩ := c
    cases l with | none => rfl | some l => cases halt
  have a := StackPhaseLink.embed_run identityPhase identity_injective (fun _ => rfl)
    (tapes s) TilingIdentityChecksTM.instructions instructions (fun _ => rfl) run
  rw [image_identity, image_identity, stop] at a
  have entry : tapes { s with
      identity := TilingIdentityChecksTM.start tile.val (d-tile.val-1) (TilingIdentityChecksTM.initialWire w) } =
      tapes s := by rw [← hs]
  rw [entry] at a
  let f := { s with identity := c }
  have b := drain_actual .identity f (.inl c.var)
  have bytes_eq : bytes f .identity = identityBits T tile := out
  rw [bytes_eq] at b
  exact ⟨_, thenRun a b, rfl, rfl, rfl⟩

private theorem matching_run {w d : Nat} (T : Instance w d) (tile : Fin d) (m : Matching)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) (s : TapesFrame)
    (entry : s.matching m = TilingMatchingBlockTM.start T m tile [] words) :
    ∃ z, RunsIn (matchEntry m s) (afterDrain z (.matching m))
        (TilingMatchingBlockTM.timeBound w d m + ((matchingBits T tile m).length+1)) ∧
      (∀ n, n ≠ m → z.matching n = s.matching n) ∧
      z.output = s.output ∧ z.reversed = (matchingBits T tile m).reverse ++ s.reversed := by
  obtain ⟨c, run, halted, out, _⟩ := TilingMatchingBlockTM.run_matching_block T m tile [] words hlen hs hp hone
  change TilingMatchingBlockTM.Cfg at c
  have stop : c.l = none := by
    obtain ⟨l, r, t⟩ := c
    cases l with | none => rfl | some l => cases halted
  have a := StackPhaseLink.embed_run (matchingPhase m) (matching_injective m) (fun _ => rfl)
    (tapes s) TilingMatchingBlockTM.instructions instructions (fun _ => rfl) run
  rw [image_matching, image_matching, stop] at a
  have lay : tapes (setMatching s m (TilingMatchingBlockTM.start T m tile [] words)) = tapes s := by
    rw [← entry]
    cases s
    simp [setMatching]
  rw [lay] at a
  let f := setMatching s m c
  have b := drain_actual (.matching m) f (.inr (.inl c.var))
  have bytes_eq : bytes f (.matching m) = matchingBits T tile m := by
    change (Function.update s.matching m c m).stk (.checks (.stream .output)) = _
    rw [Function.update_self]
    exact out
  rw [bytes_eq] at b
  refine ⟨_, thenRun a b, ?_, rfl, rfl⟩
  intro n hn
  simp [setBytes, setMatching, f, Function.update_of_ne hn]

private theorem finish_bit (s : TapesFrame) (b : Bool) (xs out : List Bool) :
    step (finishEntry { s with reversed := b :: xs, output := out }) =
      some (finishEntry { s with reversed := xs, output := b :: out }) := by all_check_step

private theorem finish_end (s : TapesFrame) :
    step (finishEntry { s with reversed := [] }) =
      some ⟨none, .inr (.inr none), tapes { s with reversed := [] }⟩ := by all_check_step

private theorem finish_run (s : TapesFrame) (xs out : List Bool) :
    RunsIn (finishEntry { s with reversed := xs, output := out })
      ⟨none, .inr (.inr none), tapes { s with reversed := [], output := xs.reverse ++ out }⟩ (xs.length+1) := by
  induction xs generalizing out with
  | nil => exact one (finish_end { s with output := out })
  | cons b xs ih =>
    have h := thenRun (one (finish_bit s b xs out)) (ih (b :: out))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length+1)] using h

/-- With the rule table and unary counters prepared for each call, emit
the entire check payload of the tile on one finite machine. -/
theorem run_all_checks {w d : Nat} (T : Instance w d) (tile : Fin d)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start T tile words) (some last)
      (timeBound w d (checkPayload T tile).length)) ∧ machine.step last = none ∧
      last.stk .output = checkPayload T tile := by
  let base (m : Matching) := TilingMatchingBlockTM.start T m tile [] words
  let s : TapesFrame := ⟨TilingIdentityChecksTM.start tile.val (d-tile.val-1) (TilingIdentityChecksTM.initialWire w),
      base, [], []⟩
  obtain ⟨z₀, a, matching_eq, o₀, r₀⟩ := identity_run T tile s rfl
  have init₀ (m : Matching) : z₀.matching m = base m := congrFun matching_eq m
  obtain ⟨z₁, b, n₁, o₁, r₁⟩ :=
    matching_run T tile (false,false) words hlen hs hp hone z₀ (init₀ _)
  have init₁ (m : Matching) (h : m ≠ (false,false)) : z₁.matching m = base m := (n₁ m h).trans (init₀ m)
  obtain ⟨z₂, c, n₂, o₂, r₂⟩ :=
    matching_run T tile (false,true) words hlen hs hp hone z₁ (init₁ _ (by decide))
  have init₂ (m : Matching) (h₁ : m ≠ (false,false)) (h₂ : m ≠ (false,true)) :
      z₂.matching m = base m := (n₂ m h₂).trans (init₁ m h₁)
  obtain ⟨z₃, e, n₃, o₃, r₃⟩ :=
    matching_run T tile (true,false) words hlen hs hp hone z₂ (init₂ _ (by decide) (by decide))
  obtain ⟨z₄, f, _, o₄, r₄⟩ :=
    matching_run T tile (true,true) words hlen hs hp hone z₃ ((n₃ _ (by decide)).trans (init₂ _ (by decide) (by decide)))
  have bytes_eq : checkPayload T tile =
      identityBits T tile ++ matchingBits T tile (false,false) ++ matchingBits T tile (false,true) ++
        matchingBits T tile (true,false) ++ matchingBits T tile (true,true) := by
    simpa [checkPayload, identityBits, matchingBits, TilingSignWord.matchingOrder, List.append_assoc]
      using checkTests_order T tile
  have rev : z₄.reversed = (checkPayload T tile).reverse := by
    rw [r₄, r₃, r₂, r₁, r₀, bytes_eq]
    simp [List.reverse_append, List.append_assoc, s]
  have out₀ : z₄.output = [] := by rw [o₄, o₃, o₂, o₁, o₀]
  have run := thenRun a (thenRun b (thenRun c (thenRun e f)))
  have endCfg : finishEntry z₄ = finishEntry { z₄ with reversed := (checkPayload T tile).reverse, output := [] } := by
    rw [← rev, ← out₀]
  change RunsIn (start T tile words) (finishEntry z₄) _ at run
  rw [endCfg] at run
  have g := finish_run z₄ (checkPayload T tile).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at g
  refine ⟨_, widen (thenRun run g) ?_, rfl, rfl⟩
  unfold timeBound
  rw [bytes_eq]
  simp [TilingSignWord.matchingOrder, List.length_append]
  omega

end NPOracle.GridTiling.TilingAllChecksTM
