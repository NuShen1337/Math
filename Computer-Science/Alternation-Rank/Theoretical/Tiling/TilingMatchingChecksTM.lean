import Theoretical.Tiling.TilingMatchingChecksTMModel
import Theoretical.Tiling.TilingPairScheduleTM
import Theoretical.Tiling.TilingCheckStreamTM

namespace NPOracle.GridTiling.TilingMatchingChecksTM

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

private theorem widen {x y : Cfg} {p q : Nat} (a : RunsIn x y p) (b : p ≤ q) : RunsIn x y q := by
  obtain ⟨a⟩ := a
  exact ⟨⟨a.toEvalsTo, a.steps_le_m.trans b⟩⟩

private theorem schedule_injective : Function.Injective schedulePhase.slot := by intro x y h; cases h; rfl

private theorem image_schedule (s prior : TilingPairScheduleTM.Cfg) (c : TilingCheckStreamTM.Cfg) :
    StackPhaseLink.image schedulePhase (tapes prior c) s =
      ⟨some (s.l.elim .afterSchedule Label.schedule), .inl s.var, tapes s c⟩ := by
  have h := StackPhaseLink.place_agrees schedulePhase schedule_injective (tapes prior c) (tapes s c)
    s.stk (fun _ => rfl) (fun k missing => by
      cases k with
      | schedule k => exact False.elim (missing ⟨k, rfl⟩)
      | stream k => cases k <;> rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def mergeStream (s : TilingPairScheduleTM.Cfg) (c : TilingCheckStreamTM.Cfg) : Tapes
  | .schedule (.pair .output) => c.stk .tests
  | k => tapes s c k

private theorem stream_injective : Function.Injective streamPhase.slot := by
  intro x y h
  cases x <;> cases y <;> cases h <;> rfl

private theorem image_stream (s : TilingPairScheduleTM.Cfg) (c prior : TilingCheckStreamTM.Cfg) :
    StackPhaseLink.image streamPhase (tapes s prior) c =
      ⟨some (c.l.elim .done Label.stream), .inr c.var, mergeStream s c⟩ := by
  have h := StackPhaseLink.place_agrees streamPhase stream_injective (tapes s prior) (mergeStream s c)
    c.stk (fun k => by cases k <;> rfl) (fun k missing => by
      cases k with
      | schedule k =>
        cases k with
        | pair k =>
          cases k with
          | output => exact False.elim (missing ⟨.tests, rfl⟩)
          | _ => rfl
        | _ => rfl
      | stream k =>
        cases k with
        | tests => rfl
        | pattern => exact False.elim (missing ⟨.pattern, rfl⟩)
        | predicate inc => exact False.elim (missing ⟨.predicate inc, rfl⟩)
        | savedWord => exact False.elim (missing ⟨.savedWord, rfl⟩)
        | index => exact False.elim (missing ⟨.index, rfl⟩)
        | savedIndex => exact False.elim (missing ⟨.savedIndex, rfl⟩)
        | reversed => exact False.elim (missing ⟨.reversed, rfl⟩)
        | output => exact False.elim (missing ⟨.output, rfl⟩))
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem loaded (s : TilingPairScheduleTM.Cfg) (predicates : Bool → List Bool) (i : Nat)
    (ts : List TilingLocalTestTM.Test) (h : s.stk (.pair .output) = ts) :
    tapes s (TilingCheckStreamTM.start predicates i []) = mergeStream s (TilingCheckStreamTM.start predicates i ts) := by
  funext k
  cases k with
  | schedule k =>
    cases k with
    | pair k =>
      cases k with
      | output => exact h
      | _ => rfl
    | _ => rfl
  | stream k => cases k <;> rfl

/-- Compile one matching group directly from its explicit rule table and
the split unary tile counters. Incoming and outgoing predicates are reused
throughout the group. -/
theorem run_matching_checks {w d : Nat} (T : Instance w d) (m : Matching) (tile : Fin d) (tail : List Bool)
    (predicates : Bool → List Bool) (i : Nat) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start T m tile tail predicates i) (some last)
        (timeBound d i (predicates true).length (predicates false).length)) ∧
      machine.step last = none ∧
      last.stk (.stream .output) = TilingCheckStreamTM.result predicates i (TilingPairRequestsTM.gridRequests T m tile) ∧
      last.stk (.schedule (.pair .rules)) = tail ∧
      last.stk (.schedule (.flags (.count .before))) = List.replicate tile.val () ∧
      last.stk (.schedule (.flags (.count .after))) = List.replicate (d - tile.val - 1) () ∧
      (∀ inc, last.stk (.stream (.predicate inc)) = predicates inc) := by
  let ts := TilingPairRequestsTM.gridRequests T m tile
  let s₀ := TilingPairScheduleTM.start T m tile tail
  let p₀ := TilingCheckStreamTM.start predicates i []
  let p₁ := TilingCheckStreamTM.start predicates i ts
  let p₂ := TilingCheckStreamTM.final predicates i ts
  obtain ⟨s₁, run, halted, out, suffix, before, after⟩ := TilingPairScheduleTM.run_schedule T m tile tail
  change TilingPairScheduleTM.Cfg at s₁
  have stop : s₁.l = none := by
    obtain ⟨l, r, t⟩ := s₁
    cases l with
    | none => rfl
    | some l => cases halted
  have a := StackPhaseLink.embed_run schedulePhase schedule_injective (fun _ => rfl)
    (tapes s₀ p₀) TilingPairScheduleTM.instructions instructions (fun _ => rfl) run
  rw [image_schedule, image_schedule, stop] at a
  have b : step ⟨some .afterSchedule, .inl s₁.var, tapes s₁ p₀⟩ =
      some ⟨some (.stream .test), .inr {}, mergeStream s₁ p₁⟩ := by
    have h := loaded s₁ predicates i ts out
    change tapes s₁ p₀ = mergeStream s₁ p₁ at h
    rw [h]
    rfl
  have c := StackPhaseLink.embed_run streamPhase stream_injective (fun _ => rfl)
    (tapes s₁ p₀) TilingCheckStreamTM.instructions instructions (fun _ => rfl)
    (TilingCheckStreamTM.run_check_stream predicates i ts).1
  rw [image_stream, image_stream] at c
  have done : step ⟨some .done, .inr {}, mergeStream s₁ p₂⟩ =
      some ⟨none, .inr {}, mergeStream s₁ p₂⟩ := rfl
  refine ⟨_, widen (thenRun a (thenRun (one b) (thenRun c (one done)))) ?_, rfl,
    rfl, suffix, before, after, fun _ => rfl⟩
  have h := TilingCheckStreamTM.timeBound_polynomial predicates i ts
  have n : ts.length = d*d := by simp [ts, TilingPairRequestsTM.gridRequests]
  rw [n] at h
  unfold timeBound
  omega

theorem run_matching_checks_exact {w d : Nat} (T : Instance w d) (m : Matching) (tile : Fin d)
    (tail : List Bool) (predicates : Bool → List Bool)
    (incoming : predicates true = TilingFormulaEncoding.incoming T m)
    (outgoing : predicates false = TilingFormulaEncoding.outgoing T m) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start T m tile tail predicates (TilingCheckStreamTM.firstWire w d m))
        (some last) (timeBound d (TilingCheckStreamTM.firstWire w d m) (predicates true).length (predicates false).length)) ∧
      machine.step last = none ∧ last.stk (.stream .output) =
        (List.finRange (d*d)).flatMap (fun j => TilingFormulaEncoding.checkTests T tile
          (TilingCheckStreamTM.pairSlot w d m j)) := by
  obtain ⟨last, run, halt, out, _⟩ := run_matching_checks T m tile tail predicates (TilingCheckStreamTM.firstWire w d m)
  rw [TilingCheckStreamTM.result_eq_matching_checks T tile m predicates incoming outgoing] at out
  exact ⟨last, run, halt, out⟩

end NPOracle.GridTiling.TilingMatchingChecksTM
