import Theoretical.Tiling.TilingTilePayloadTMModel
import Theoretical.Tiling.TilingLegalTM
import Theoretical.Tiling.TilingAllFeaturesTM
import Theoretical.Tiling.TilingAllChecksTM

namespace NPOracle.GridTiling.TilingTilePayloadTM

open Turing StateTransition ThresholdEncoding

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (x y : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step x (some y) n)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {x y z : Cfg} {p q : Nat} (a : RunsIn x y p) (b : RunsIn y z q) :
    RunsIn x z (p+q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q x y (some z) a b⟩

private theorem legal_injective : Function.Injective legalPhase.slot := by intro x y h; cases h; rfl
private theorem features_injective : Function.Injective featuresPhase.slot := by intro x y h; cases h; rfl
private theorem checks_injective : Function.Injective checksPhase.slot := by intro x y h; cases h; rfl

private theorem image_legal (s : Frame) (c : TilingLegalTM.Cfg) :
    StackPhaseLink.image legalPhase (tapes s) c =
      ⟨some (c.l.elim (.drain .legal) Label.legal), .inl c.var, tapes { s with legal := c }⟩ := by
  have h := StackPhaseLink.place_agrees legalPhase legal_injective (tapes s) (tapes { s with legal := c })
    c.stk (fun _ => rfl) (fun k missing => by
      cases k with
      | legal k => exact False.elim (missing ⟨k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem image_features (s : Frame) (c : TilingAllFeaturesTM.Cfg) :
    StackPhaseLink.image featuresPhase (tapes s) c =
      ⟨some (c.l.elim (.drain .features) Label.features), .inr (.inl c.var), tapes { s with features := c }⟩ := by
  have h := StackPhaseLink.place_agrees featuresPhase features_injective (tapes s) (tapes { s with features := c })
    c.stk (fun _ => rfl) (fun k missing => by
      cases k with
      | features k => exact False.elim (missing ⟨k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem image_checks (s : Frame) (c : TilingAllChecksTM.Cfg) :
    StackPhaseLink.image checksPhase (tapes s) c =
      ⟨some (c.l.elim (.drain .checks) Label.checks), .inr (.inr (.inl c.var)), tapes { s with checks := c }⟩ := by
  have h := StackPhaseLink.place_agrees checksPhase checks_injective (tapes s) (tapes { s with checks := c })
    c.stk (fun _ => rfl) (fun k missing => by
      cases k with
      | checks k => exact False.elim (missing ⟨k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def bytes (s : Frame) : Block → List Bool
  | .legal => s.legal.stk (.inl .output)
  | .features => s.features.stk .output
  | .checks => s.checks.stk .output

private def setBytes (s : Frame) (xs : List Bool) : Block → Frame
  | .legal => { s with legal := { s.legal with stk := Function.update s.legal.stk (.inl .output) xs } }
  | .features => { s with features := { s.features with stk := Function.update s.features.stk .output xs } }
  | .checks => { s with checks := { s.checks with stk := Function.update s.checks.stk .output xs } }

private theorem bytes_self (s : Frame) (b : Block) : setBytes s (bytes s b) b = s := by
  cases b <;> cases s <;> simp [setBytes, bytes]

private def afterDrain (s : Frame) : Block → Cfg
  | .legal => ⟨some (.features TilingAllFeaturesTM.main), .inr (.inl featureRegister), tapes s⟩
  | .features => ⟨some (.checks (.identity (.flags (.emit .after)))), .inr (.inr (.inl checkRegister)), tapes s⟩
  | .checks => ⟨some .finish, neutral, tapes s⟩

private def drainEntry (b : Block) (s : Frame) (r : Register) : Cfg := ⟨some (.drain b), r, tapes s⟩

local macro "payload_step" : tactic =>
  `(tactic| simp [step, drainEntry, afterDrain, tapes, setBytes, instructions, drain, afterBlock, jump,
    savedToken, TM2.step, TM2.stepAux, Function.update] <;>
    funext k <;> cases k with
    | legal k => cases k with | inl k => cases k <;> rfl | _ => rfl
    | features k => cases k <;> rfl
    | checks k => cases k <;> rfl
    | _ => rfl)

private theorem drain_bit (b : Block) (s : Frame) (r : Register) (x : Bool) (xs : List Bool) :
    step (drainEntry b (setBytes s (x::xs) b) r) =
      some (drainEntry b (setBytes { s with reversed := some x :: s.reversed } xs b) neutral) := by
  cases b <;> payload_step

private theorem drain_end (b : Block) (s : Frame) (r : Register) :
    step (drainEntry b (setBytes s [] b) r) = some (afterDrain (setBytes { s with reversed := none :: s.reversed } [] b) b) := by
  cases b <;> payload_step

private theorem drain_run (b : Block) (s : Frame) (r : Register) (xs : List Bool) :
    RunsIn (drainEntry b (setBytes s xs b) r)
      (afterDrain (setBytes { s with reversed := (TilingRecordFrameTM.markBlock xs).reverse ++ s.reversed } [] b) b)
      (xs.length+1) := by
  induction xs generalizing s r with
  | nil => exact one (drain_end b s r)
  | cons x xs ih =>
    have h := thenRun (one (drain_bit b s r x xs)) (ih { s with reversed := some x :: s.reversed } neutral)
    simpa only [TilingRecordFrameTM.markBlock, List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.nil_append, List.length_cons, Nat.add_comm 1 (xs.length+1)] using h

private theorem drain_actual (b : Block) (s : Frame) (r : Register) :
    RunsIn (drainEntry b s r)
      (afterDrain (setBytes { s with reversed := (TilingRecordFrameTM.markBlock (bytes s b)).reverse ++ s.reversed } [] b) b)
      ((bytes s b).length+1) := by
  simpa only [bytes_self] using drain_run b s r (bytes s b)

private def finishEntry (s : Frame) : Cfg := ⟨some .finish, neutral, tapes s⟩

private theorem finish_bit (s : Frame) (x : Option Bool) (xs out : List (Option Bool)) :
    step (finishEntry { s with reversed := x :: xs, output := out }) =
      some (finishEntry { s with reversed := xs, output := x :: out }) := by unfold finishEntry; payload_step

private theorem finish_end (s : Frame) :
    step (finishEntry { s with reversed := [] }) =
      some ⟨none, neutral, tapes { s with reversed := [] }⟩ := by unfold finishEntry; payload_step

private theorem finish_run (s : Frame) (xs out : List (Option Bool)) :
    RunsIn (finishEntry { s with reversed := xs, output := out })
      ⟨none, neutral, tapes { s with reversed := [], output := xs.reverse ++ out }⟩ (xs.length+1) := by
  induction xs generalizing out with
  | nil => exact one (finish_end { s with output := out })
  | cons x xs ih =>
    have h := thenRun (one (finish_bit s x xs out)) (ih (x :: out))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length+1)] using h

private theorem marked_length (r : TilingRecordFrameTM.Row) :
    r.marked.length = r.legal.length+r.features.length+r.checks.length+3 := by
  simp [TilingRecordFrameTM.Row.marked, TilingRecordFrameTM.markBlock, List.length_append]
  omega

private theorem clock_arithmetic (a b c x y z len : Nat) (h : len = x+y+z+3) :
    a+(x+1+(b+(y+1+(c+(z+1)))))+(len+1) = a+b+c+2*len+1 := by omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- Produce the complete legal, feature, and compatibility payload of one
tile. The emitted separators are consumed by the record-frame machine. -/
theorem run_tile_payload {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start T tile words) (some last) (timeBound T tile)) ∧
      machine.step last = none ∧ last.stk .output = (row T tile).marked := by
  let corner := tile == T.cornerTile
  let r := row T tile
  let f₀ := TilingAllFeaturesTM.start w d words
  let c₀ := TilingAllChecksTM.start T tile words
  let s₀ : Frame := ⟨TilingLegalTM.start w words corner, f₀, c₀, [], []⟩
  let legal := TilingLegalTM.final w words corner
  have a := StackPhaseLink.embed_run legalPhase legal_injective (fun _ => rfl)
    (tapes s₀) TilingLegalTM.instructions instructions (fun _ => rfl) (TilingLegalTM.run_legal w words corner hlen).1
  rw [image_legal, image_legal] at a
  let legalFrame := { s₀ with legal }
  let s₁ := setBytes { legalFrame with reversed := (TilingRecordFrameTM.markBlock r.legal).reverse ++ legalFrame.reversed }
    [] .legal
  have emitLegal := drain_actual .legal legalFrame (.inl none)
  have legalOut : bytes legalFrame .legal = r.legal := TilingLegalTM.result_eq_legal T tile words hlen hs hp hone
  rw [legalOut] at emitLegal
  change RunsIn _ (afterDrain s₁ .legal) _ at emitLegal
  obtain ⟨features, runFeatures, stopFeatures, featuresOut⟩ := TilingAllFeaturesTM.run_all_features T words hlen hs hp hone
  change TilingAllFeaturesTM.Cfg at features
  have stopF : features.l = none := by
    obtain ⟨l, r, t⟩ := features
    cases l with | none => rfl | some l => cases stopFeatures
  have b := StackPhaseLink.embed_run featuresPhase features_injective (fun _ => rfl)
    (tapes s₁) TilingAllFeaturesTM.instructions instructions (fun _ => rfl) runFeatures
  rw [image_features, image_features, stopF] at b
  let featureFrame := { s₁ with features }
  let s₂ := setBytes { featureFrame with reversed := (TilingRecordFrameTM.markBlock r.features).reverse ++ s₁.reversed }
    [] .features
  have emitFeatures := drain_actual .features featureFrame (.inr (.inl features.var))
  rw [show bytes featureFrame .features = r.features from featuresOut] at emitFeatures
  change RunsIn _ (afterDrain s₂ .features) _ at emitFeatures
  obtain ⟨checks, runChecks, stopChecks, checksOut⟩ := TilingAllChecksTM.run_all_checks T tile words hlen hs hp hone
  change TilingAllChecksTM.Cfg at checks
  have stopC : checks.l = none := by
    obtain ⟨l, r, t⟩ := checks
    cases l with | none => rfl | some l => cases stopChecks
  have c := StackPhaseLink.embed_run checksPhase checks_injective (fun _ => rfl)
    (tapes s₂) TilingAllChecksTM.instructions instructions (fun _ => rfl) runChecks
  rw [image_checks, image_checks, stopC] at c
  let checkFrame := { s₂ with checks }
  let s₃ := setBytes { checkFrame with reversed := (TilingRecordFrameTM.markBlock r.checks).reverse ++ s₂.reversed }
    [] .checks
  have emitChecks := drain_actual .checks checkFrame (.inr (.inr (.inl checks.var)))
  rw [show bytes checkFrame .checks = r.checks from checksOut] at emitChecks
  change RunsIn _ (finishEntry s₃) _ at emitChecks
  have rev : s₃.reversed = r.marked.reverse := by
    simp [s₃, s₂, s₁, s₀, legalFrame, checkFrame, featureFrame, setBytes, TilingRecordFrameTM.Row.marked, List.reverse_append,
      List.append_assoc]
  have run := thenRun a (thenRun emitLegal (thenRun b (thenRun emitFeatures (thenRun c emitChecks))))
  have last : finishEntry s₃ = finishEntry { s₃ with reversed := r.marked.reverse, output := [] } := by
    rw [← rev]
    rfl
  rw [last] at run
  have f := finish_run s₃ r.marked.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at f
  have all := thenRun run f
  have clock : TilingLegalTM.timeBound w + (r.legal.length+1 + (TilingAllFeaturesTM.timeBound T +
      (r.features.length+1 + (TilingAllChecksTM.timeBound w d r.checks.length + (r.checks.length+1))))) +
      (r.marked.length+1) = timeBound T tile := by
    exact clock_arithmetic _ _ _ _ _ _ _ (marked_length r)
  change RunsIn (start T tile words) _ (TilingLegalTM.timeBound w + (r.legal.length+1 +
    (TilingAllFeaturesTM.timeBound T + (r.features.length+1 +
      (TilingAllChecksTM.timeBound w d r.checks.length + (r.checks.length+1))))) + (r.marked.length+1)) at all
  rw [clock] at all
  exact ⟨_, all, rfl, rfl⟩

end NPOracle.GridTiling.TilingTilePayloadTM
