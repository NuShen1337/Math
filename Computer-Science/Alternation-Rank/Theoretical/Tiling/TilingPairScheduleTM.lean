import Theoretical.Tiling.TilingPairScheduleTMModel
import Theoretical.Tiling.TilingEqualityFlagsTM
import Theoretical.Tiling.TilingPairRequestsTM

namespace NPOracle.GridTiling.TilingPairScheduleTM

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

private theorem widen {x y : Cfg} {p q : Nat} (a : RunsIn x y p) (h : p ≤ q) : RunsIn x y q := by
  obtain ⟨a⟩ := a
  exact ⟨⟨a.toEvalsTo, a.steps_le_m.trans h⟩⟩

private theorem flags_injective : Function.Injective flagsPhase.slot := by intro x y h; cases h; rfl

private theorem image_flags (f prior : TilingEqualityFlagsTM.Cfg) (rules : List Bool) :
    StackPhaseLink.image flagsPhase (frame prior rules) f =
      ⟨some (f.l.elim .enterPairs Label.flags), .inl f.var, frame f rules⟩ := by
  have h := StackPhaseLink.place_agrees flagsPhase flags_injective (frame prior rules) (frame f rules)
    f.stk (fun _ => rfl) (fun k missing => by
      cases k with
      | flags k => exact False.elim (missing ⟨k, rfl⟩)
      | pair k => cases k <;> rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def mergePair (f : TilingEqualityFlagsTM.Cfg) (p : TilingPairRequestsTM.Cfg) : Tapes
  | .flags .rows => p.stk .rowFlags
  | .flags .columns => p.stk .colFlags
  | .flags k => f.stk k
  | .pair .rowFlags | .pair .colFlags => []
  | .pair k => p.stk k

private theorem pair_injective : Function.Injective pairPhase.slot := by
  intro x y h
  cases x <;> cases y <;> cases h <;> rfl

private theorem image_pair (f : TilingEqualityFlagsTM.Cfg) (p : TilingPairRequestsTM.Cfg) (rules : List Bool) :
    StackPhaseLink.image pairPhase (frame f rules) p =
      ⟨some (p.l.elim .done Label.pair), .inr p.var, mergePair f p⟩ := by
  have h := StackPhaseLink.place_agrees pairPhase pair_injective (frame f rules) (mergePair f p)
    p.stk (fun k => by cases k <;> rfl) (fun k missing => by
      cases k with
      | flags k =>
        cases k with
        | rows => exact False.elim (missing ⟨.rowFlags, rfl⟩)
        | columns => exact False.elim (missing ⟨.colFlags, rfl⟩)
        | _ => rfl
      | pair k =>
        cases k with
        | rowFlags | colFlags => rfl
        | rules => exact False.elim (missing ⟨.rules, rfl⟩)
        | savedCols => exact False.elim (missing ⟨.savedCols, rfl⟩)
        | reversed => exact False.elim (missing ⟨.reversed, rfl⟩)
        | output => exact False.elim (missing ⟨.output, rfl⟩))
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem flag_tapes {w d : Nat} (T : Instance w d) (m : Matching) (tile : Fin d) (tail : List Bool) :
    frame (TilingEqualityFlagsTM.final tile.val (d - tile.val - 1)) (encodeTable (permitted T m.1) ++ tail) =
      mergePair (TilingEqualityFlagsTM.final tile.val (d - tile.val - 1))
        (TilingPairRequestsTM.gridStart T m tile tail) := by
  funext k
  cases k with
  | flags k =>
    cases k with
    | rows | columns => exact TilingEqualityFlagsTM.flags_eq_equalityFlags tile
    | _ => rfl
  | pair k => cases k <;> rfl

/-- On one finite machine, prepare equality tests from the split unary tile
counters and scan the binary adjacency table in the original order. -/
theorem run_schedule {w d : Nat} (T : Instance w d) (m : Matching) (tile : Fin d) (tail : List Bool) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start T m tile tail) (some last) (timeBound d)) ∧
      machine.step last = none ∧ last.stk (.pair .output) = TilingPairRequestsTM.gridRequests T m tile ∧
      last.stk (.pair .rules) = tail ∧
      last.stk (.flags (.count .before)) = List.replicate tile.val () ∧
      last.stk (.flags (.count .after)) = List.replicate (d - tile.val - 1) () := by
  let f₀ := TilingEqualityFlagsTM.start tile.val (d - tile.val - 1)
  let f₁ := TilingEqualityFlagsTM.final tile.val (d - tile.val - 1)
  let rules := encodeTable (permitted T m.1) ++ tail
  let p₀ := TilingPairRequestsTM.gridStart T m tile tail
  have a := StackPhaseLink.embed_run flagsPhase flags_injective (fun _ => rfl)
    (frame f₀ rules) TilingEqualityFlagsTM.instructions instructions (fun _ => rfl)
    (TilingEqualityFlagsTM.run_flags tile.val (d - tile.val - 1)).1
  rw [image_flags, image_flags] at a
  have entry : step ⟨some .enterPairs, .inl false, frame f₁ rules⟩ =
      some ⟨some (.pair .row), .inr {}, mergePair f₁ p₀⟩ := by
    have h := flag_tapes T m tile tail
    change frame f₁ rules = mergePair f₁ p₀ at h
    rw [h]
    rfl
  obtain ⟨p₁, run, halt, out, suffix⟩ := TilingPairRequestsTM.run_grid_requests T m tile tail
  change TilingPairRequestsTM.Cfg at p₁
  have stop : p₁.l = none := by
    obtain ⟨l, r, t⟩ := p₁
    cases l with
    | none => rfl
    | some l => cases halt
  have b := StackPhaseLink.embed_run pairPhase pair_injective (fun _ => rfl)
    (frame f₁ rules) TilingPairRequestsTM.instructions instructions (fun _ => rfl) run
  rw [image_pair, image_pair, stop] at b
  have done : step ⟨some .done, .inr p₁.var, mergePair f₁ p₁⟩ =
      some ⟨none, .inr p₁.var, mergePair f₁ p₁⟩ := rfl
  refine ⟨_, widen (thenRun a (thenRun (one entry) (thenRun b (one done)))) ?_, rfl, out, suffix, rfl, rfl⟩
  unfold timeBound TilingEqualityFlagsTM.timeBound TilingPairRequestsTM.timeBound
  have h := tile.isLt
  have width : tile.val + (d - tile.val - 1) = d - 1 := by omega
  have positive : 1 ≤ d := by omega
  rw [width]
  nlinarith only [Nat.sub_le d 1, positive, Nat.zero_le (d^2)]

end NPOracle.GridTiling.TilingPairScheduleTM
