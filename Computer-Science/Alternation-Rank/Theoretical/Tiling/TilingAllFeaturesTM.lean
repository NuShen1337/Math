import Theoretical.Tiling.TilingAllFeaturesTMModel
import Theoretical.Tiling.TilingFeatureMarkerTM
import Theoretical.Tiling.TilingFeatureBlockTM
import Theoretical.Tiling.TilingFeatureOrder

namespace NPOracle.GridTiling.TilingAllFeaturesTM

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

private theorem real_injective : Function.Injective realPhase.slot := by intro x y h; cases h; rfl

private theorem image_real (s : Frame) (c : TilingFeatureMarkerTM.Cfg) :
    StackPhaseLink.image realPhase (tapes s) c =
      ⟨some (c.l.elim (.drain .realMark) Label.realMark), .inl c.var, tapes { s with realMark := c }⟩ := by
  have h := StackPhaseLink.place_agrees realPhase real_injective (tapes s) (tapes { s with realMark := c })
    c.stk (fun _ => rfl) (fun k missing => by
      cases k with
      | realMark k => exact False.elim (missing ⟨k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem matching_injective (m : Matching) : Function.Injective (matchingPhase m).slot := by
  intro x y h
  cases h
  rfl

private def setMatching (s : Frame) (m : Matching) (c : TilingFeatureBlockTM.Cfg) : Frame :=
  { s with matching := Function.update s.matching m c }

private theorem image_matching (s : Frame) (m : Matching) (c : TilingFeatureBlockTM.Cfg) :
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

private def bytes (s : Frame) : Group → List Bool
  | .realMark => s.realMark.stk (.agreement (.splice .output))
  | .matching m => (s.matching m).stk .output

private def setBytes (s : Frame) (xs : List Bool) : Group → Frame
  | .realMark => { s with
      realMark := { s.realMark with stk := Function.update s.realMark.stk (.agreement (.splice .output)) xs } }
  | .matching m =>
    setMatching s m { s.matching m with stk := Function.update (s.matching m).stk .output xs }

private theorem bytes_self (s : Frame) (g : Group) : setBytes s (bytes s g) g = s := by
  cases g <;> cases s <;> simp [setBytes, bytes, setMatching]

private def matchEntry (m : Matching) (s : Frame) : Cfg :=
  ⟨some (.matching m (TilingFeatureBlockTM.main m)), .inr (.inl matchingRegister), tapes s⟩

private def finishEntry (s : Frame) : Cfg :=
  ⟨some .finish, .inr (.inr none), tapes s⟩

private def afterDrain (s : Frame) : Group → Cfg
  | .realMark => matchEntry (false, false) s
  | .matching (false, false) => matchEntry (false, true) s
  | .matching (false, true) => matchEntry (true, false) s
  | .matching (true, false) => matchEntry (true, true) s
  | .matching (true, true) => finishEntry s

private def drainEntry (g : Group) (s : Frame) (r : Register) : Cfg :=
  ⟨some (.drain g), r, tapes s⟩

local macro "all_feature_step" : tactic =>
  `(tactic| simp [step, drainEntry, afterDrain, matchEntry, finishEntry, tapes, setBytes, setMatching,
    instructions, drain, Group.next, enterMatching, readBit, savedBit, TM2.step, TM2.stepAux, Function.update] <;>
    funext k <;> cases k with
    | realMark k =>
      cases k with
      | agreement k => cases k with | splice k => cases k <;> rfl | _ => rfl
      | _ => rfl
    | _ => rfl)

private theorem drain_bit (g : Group) (s : Frame) (r : Register) (b : Bool) (xs : List Bool) :
    step (drainEntry g (setBytes s (b::xs) g) r) =
      some (drainEntry g (setBytes { s with reversed := b :: s.reversed } xs g) (.inr (.inr none))) := by
  cases g with
  | realMark => all_feature_step
  | matching m =>
    simp [step, drainEntry, tapes, setBytes, setMatching, instructions, drain, readBit, savedBit,
      TM2.step, TM2.stepAux, Function.update_self]
    funext k
    cases k with
    | matching m' k =>
      by_cases he : m' = m
      · subst m'
        by_cases hk : k = .output
        · subst k
          simp [tapes]
        · have hn : Stack.matching m k ≠ Stack.matching m .output :=
            fun eq => hk (Stack.matching.inj eq).2
          simp [tapes, Function.update_of_ne hn, Function.update_of_ne hk]
      · have hn : Stack.matching m' k ≠ Stack.matching m .output :=
          fun eq => he (Stack.matching.inj eq).1
        simp [tapes, Function.update_of_ne he, Function.update_of_ne hn]
    | _ => rfl

private theorem drain_end (g : Group) (s : Frame) (r : Register) :
    step (drainEntry g (setBytes s [] g) r) = some (afterDrain (setBytes s [] g) g) := by
  cases g with
  | realMark => all_feature_step
  | matching m =>
    obtain ⟨a, b⟩ := m
    cases a <;> cases b <;>
      simp [step, drainEntry, afterDrain, matchEntry, finishEntry, tapes, setBytes, setMatching, instructions,
        drain, Group.next, enterMatching, readBit, savedBit, TM2.step, TM2.stepAux, Function.update_self]

private theorem drain_run (g : Group) (s : Frame) (r : Register) (xs : List Bool) :
    RunsIn (drainEntry g (setBytes s xs g) r)
      (afterDrain (setBytes { s with reversed := xs.reverse ++ s.reversed } [] g) g) (xs.length+1) := by
  induction xs generalizing s r with
  | nil => exact one (drain_end g s r)
  | cons b xs ih =>
    have h := thenRun (one (drain_bit g s r b xs)) (ih { s with reversed := b :: s.reversed } (.inr (.inr none)))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length+1)] using h

private theorem drain_actual (g : Group) (s : Frame) (r : Register) :
    RunsIn (drainEntry g s r)
      (afterDrain (setBytes { s with reversed := (bytes s g).reverse ++ s.reversed } [] g) g) ((bytes s g).length+1) := by
  simpa only [bytes_self] using drain_run g s r (bytes s g)

private theorem real_run {w d : Nat} (T : Instance w d) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) (s : Frame)
    (entry : s.realMark = TilingFeatureMarkerTM.start .real w (TilingFeatureMarkerTM.slotWire w d .real) words) :
    ∃ z, RunsIn ⟨some main, .inl markerRegister, tapes s⟩ (matchEntry (false,false) z)
        (TilingFeatureMarkerTM.timeBound w (TilingFeatureMarkerTM.slotWire w d .real) + ((realBits T).length+1)) ∧
      z.matching = s.matching ∧ z.output = s.output ∧ z.reversed = (realBits T).reverse ++ s.reversed := by
  obtain ⟨c, run, halt, out⟩ := TilingFeatureMarkerTM.run_encoded_marker T .real words hlen hs hp hone
  change TilingFeatureMarkerTM.Cfg at c
  have stop : c.l = none := by
    obtain ⟨l, r, t⟩ := c
    cases l with | none => rfl | some l => cases halt
  have a := StackPhaseLink.embed_run realPhase real_injective (fun _ => rfl)
    (tapes s) TilingFeatureMarkerTM.instructions instructions (fun _ => rfl) run
  rw [image_real, image_real, stop] at a
  let p := TilingFeatureMarkerTM.start .real w (TilingFeatureMarkerTM.slotWire w d .real) words
  have init : tapes { s with realMark := p } = tapes s := by rw [show p = s.realMark from entry.symm]
  rw [init] at a
  let f := { s with realMark := c }
  have b := drain_actual .realMark f (.inl c.var)
  rw [show bytes f .realMark = realBits T from out] at b
  exact ⟨_, thenRun a b, rfl, rfl, rfl⟩

private theorem matching_run {w d : Nat} (T : Instance w d) (m : Matching)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) (s : Frame)
    (entry : s.matching m = TilingFeatureBlockTM.start m w d words) :
    ∃ z, RunsIn (matchEntry m s) (afterDrain z (.matching m))
        (TilingFeatureBlockTM.timeBound m w d (TilingFeatureBlockTM.matchingPayload T m).length +
          ((TilingFeatureBlockTM.matchingPayload T m).length+1)) ∧
      (∀ n, n ≠ m → z.matching n = s.matching n) ∧
      z.output = s.output ∧ z.reversed = (TilingFeatureBlockTM.matchingPayload T m).reverse ++ s.reversed := by
  obtain ⟨c, run, halted, out⟩ := TilingFeatureBlockTM.run_feature_block T m words hlen hs hp hone
  change TilingFeatureBlockTM.Cfg at c
  have stop : c.l = none := by
    obtain ⟨l, r, t⟩ := c
    cases l with | none => rfl | some l => cases halted
  have a := StackPhaseLink.embed_run (matchingPhase m) (matching_injective m) (fun _ => rfl)
    (tapes s) (TilingFeatureBlockTM.instructions m) instructions (fun _ => rfl) run
  rw [image_matching, image_matching, stop] at a
  have lay : tapes (setMatching s m (TilingFeatureBlockTM.start m w d words)) = tapes s := by
    rw [← entry]
    cases s
    simp [setMatching]
  rw [lay] at a
  let f := setMatching s m c
  have b := drain_actual (.matching m) f (.inr (.inl c.var))
  have bytes_eq : bytes f (.matching m) = TilingFeatureBlockTM.matchingPayload T m := by
    change (Function.update s.matching m c m).stk .output = _
    rw [Function.update_self]
    exact out
  rw [bytes_eq] at b
  refine ⟨_, thenRun a b, ?_, rfl, rfl⟩
  intro n hn
  simp [setBytes, setMatching, f, Function.update_of_ne hn]

private theorem finish_bit (s : Frame) (b : Bool) (xs out : List Bool) :
    step (finishEntry { s with reversed := b :: xs, output := out }) =
      some (finishEntry { s with reversed := xs, output := b :: out }) := by all_feature_step

private theorem finish_end (s : Frame) :
    step (finishEntry { s with reversed := [] }) =
      some ⟨none, .inr (.inr none), tapes { s with reversed := [] }⟩ := by all_feature_step

private theorem finish_run (s : Frame) (xs out : List Bool) :
    RunsIn (finishEntry { s with reversed := xs, output := out })
      ⟨none, .inr (.inr none), tapes { s with reversed := [], output := xs.reverse ++ out }⟩ (xs.length+1) := by
  induction xs generalizing out with
  | nil => exact one (finish_end { s with output := out })
  | cons b xs ih =>
    have h := thenRun (one (finish_bit s b xs out)) (ih (b :: out))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length+1)] using h

set_option maxRecDepth 4096 in
private theorem run_prefix {w d : Nat} (T : Instance w d)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    ∃ z : Frame, RunsIn (start w d words) (matchEntry (true,false) z)
        (realCost T + (matchCost T (false,false)+matchCost T (false,true))) ∧
      z.matching (true,false) = TilingFeatureBlockTM.start (true,false) w d words ∧
      z.matching (true,true) = TilingFeatureBlockTM.start (true,true) w d words ∧ z.output = [] ∧
      z.reversed = (TilingFeatureBlockTM.matchingPayload T (false,true)).reverse ++
        (TilingFeatureBlockTM.matchingPayload T (false,false)).reverse ++ (realBits T).reverse := by
  let base (m : Matching) := TilingFeatureBlockTM.start m w d words
  let s : Frame := ⟨TilingFeatureMarkerTM.start .real w (TilingFeatureMarkerTM.slotWire w d .real) words,
    base, [], []⟩
  obtain ⟨z₀, a, matching_eq, o₀, r₀⟩ := real_run T words hlen hs hp hone s rfl
  have init₀ (m : Matching) : z₀.matching m = base m := congrFun matching_eq m
  obtain ⟨z₁, b, n₁, o₁, r₁⟩ := matching_run T (false,false) words hlen hs hp hone z₀ (init₀ _)
  have init₁ (m : Matching) (h : m ≠ (false,false)) : z₁.matching m = base m := (n₁ m h).trans (init₀ m)
  obtain ⟨z₂, c, n₂, o₂, r₂⟩ := matching_run T (false,true) words hlen hs hp hone z₁ (init₁ _ (by decide))
  have init₂ (m : Matching) (h₁ : m ≠ (false,false)) (h₂ : m ≠ (false,true)) :
      z₂.matching m = base m := (n₂ m h₂).trans (init₁ m h₁)
  refine ⟨z₂, thenRun a (thenRun b c), init₂ _ (by decide) (by decide), init₂ _ (by decide) (by decide), ?_, ?_⟩
  · rw [o₂, o₁, o₀]
  · rw [r₂, r₁, r₀]
    simp only [s, List.append_nil, List.append_assoc]

set_option maxRecDepth 4096 in
private theorem run_suffix {w d : Nat} (T : Instance w d)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) (s : Frame)
    (start₀ : s.matching (true,false) = TilingFeatureBlockTM.start (true,false) w d words)
    (start₁ : s.matching (true,true) = TilingFeatureBlockTM.start (true,true) w d words) :
    ∃ z : Frame, RunsIn (matchEntry (true,false) s) (finishEntry z)
        (matchCost T (true,false)+matchCost T (true,true)) ∧ z.output = s.output ∧
      z.reversed = (TilingFeatureBlockTM.matchingPayload T (true,true)).reverse ++
        (TilingFeatureBlockTM.matchingPayload T (true,false)).reverse ++ s.reversed := by
  obtain ⟨z₀, e, n₀, o₀, r₀⟩ := matching_run T (true,false) words hlen hs hp hone s start₀
  obtain ⟨z₁, f, _, o₁, r₁⟩ := matching_run T (true,true) words hlen hs hp hone z₀ ((n₀ _ (by decide)).trans start₁)
  refine ⟨z₁, thenRun e f, o₁.trans o₀, ?_⟩
  rw [r₁, r₀]
  simp only [List.append_assoc]

private theorem payload_length {w d : Nat} (T : Instance w d) : featurePayload T =
    realBits T ++ TilingFeatureBlockTM.matchingPayload T (false,false) ++
      TilingFeatureBlockTM.matchingPayload T (false,true) ++
      TilingFeatureBlockTM.matchingPayload T (true,false) ++ TilingFeatureBlockTM.matchingPayload T (true,true) := by
  have format : featurePayload T = realBits T ++ TilingSignWord.matchingOrder.flatMap (TilingFeatureBlockTM.matchingPayload T) :=
    featureTests_order T
  simpa [TilingSignWord.matchingOrder, List.append_assoc] using format

private theorem run_reversed {w d : Nat} (T : Instance w d)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    ∃ z : Frame, RunsIn (start w d words) (finishEntry z) (scanClock T) ∧
      z.reversed = (featurePayload T).reverse ∧ z.output = [] := by
  obtain ⟨s, front, s₀, s₁, preOut, preRev⟩ := run_prefix T words hlen hs hp hone
  obtain ⟨z, back, out, rev⟩ := run_suffix T words hlen hs hp hone s s₀ s₁
  refine ⟨z, thenRun front back, ?_, out.trans preOut⟩
  rw [rev, preRev, payload_length]
  simp only [List.reverse_append, List.append_assoc]

set_option maxRecDepth 4096 in
/-- Generate the real-mark test and all four matching groups. Each group
executes both coordinate loops on this finite machine. -/
theorem run_all_features {w d : Nat} (T : Instance w d)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start w d words) (some last) (timeBound T)) ∧
      machine.step last = none ∧ last.stk .output = featurePayload T := by
  obtain ⟨z, run, rev, out⟩ := run_reversed T words hlen hs hp hone
  have endCfg : finishEntry z = finishEntry { z with reversed := (featurePayload T).reverse, output := [] } := by
    rw [← rev, ← out]
  rw [endCfg] at run
  have g := finish_run z (featurePayload T).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at g
  exact ⟨_, thenRun run g, rfl, rfl⟩

end NPOracle.GridTiling.TilingAllFeaturesTM

