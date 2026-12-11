import Theoretical.Tiling.TilingIdentityChecksTMModel
import Theoretical.Tiling.TilingEqualityFlagsTM
import Theoretical.Tiling.TilingCheckStreamTM
import Theoretical.Tiling.TilingCheckOrder

namespace NPOracle.GridTiling.TilingIdentityChecksTM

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

private theorem flags_injective : Function.Injective flagsPhase.slot := by intro x y h; cases h; rfl

private theorem image_flags (f prior : TilingEqualityFlagsTM.Cfg) (c : TilingCheckStreamTM.Cfg) :
    StackPhaseLink.image flagsPhase (tapes prior c) f =
      ⟨some (f.l.elim .afterFlags Label.flags), .inr (some f.var), tapes f c⟩ := by
  have h := StackPhaseLink.place_agrees flagsPhase flags_injective (tapes prior c) (tapes f c)
    f.stk (fun _ => rfl) (fun k missing => by
      cases k with
      | flags k => exact False.elim (missing ⟨k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem stream_injective : Function.Injective streamPhase.slot := by intro x y h; cases h; rfl

private theorem image_stream (f : TilingEqualityFlagsTM.Cfg) (c prior : TilingCheckStreamTM.Cfg) :
    StackPhaseLink.image streamPhase (tapes f prior) c =
      ⟨some (c.l.elim .done Label.stream), .inl c.var, tapes f c⟩ := by
  have h := StackPhaseLink.place_agrees streamPhase stream_injective (tapes f prior) (tapes f c)
    c.stk (fun _ => rfl) (fun k missing => by
      cases k with
      | stream k => exact False.elim (missing ⟨k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def prepared (f : TilingEqualityFlagsTM.Cfg) (c : TilingCheckStreamTM.Cfg)
    (rows saved : List Bool) (ts : List TilingLocalTestTM.Test) : Tapes
  | .flags .rows => rows
  | .stream .tests => ts
  | .saved => saved
  | k => tapes f c k

private def copyCfg (l : Label) (f : TilingEqualityFlagsTM.Cfg) (c : TilingCheckStreamTM.Cfg)
    (rows saved : List Bool) (ts : List TilingLocalTestTM.Test) : Cfg :=
  ⟨some l, .inr none, prepared f c rows saved ts⟩

local macro "identity_step" : tactic =>
  `(tactic| simp [step, copyCfg, prepared, instructions, savedBit, jump, TM2.step, TM2.stepAux, Function.update] <;>
    funext k <;> cases k with
    | flags k => cases k <;> rfl
    | stream k => cases k <;> rfl
    | _ => rfl)

private theorem collect_bit (f : TilingEqualityFlagsTM.Cfg) (c : TilingCheckStreamTM.Cfg)
    (b : Bool) (rows saved : List Bool) :
    step (copyCfg .read f c (b :: rows) saved []) =
      some (copyCfg .read f c rows (b :: saved) []) := by identity_step

private theorem collect_end (f : TilingEqualityFlagsTM.Cfg) (c : TilingCheckStreamTM.Cfg) (saved : List Bool) :
    step (copyCfg .read f c [] saved []) = some (copyCfg .restore f c [] saved []) := by identity_step

private theorem collect_run (f : TilingEqualityFlagsTM.Cfg) (c : TilingCheckStreamTM.Cfg) (rows saved : List Bool) :
    RunsIn (copyCfg .read f c rows saved [])
      (copyCfg .restore f c [] (rows.reverse ++ saved) []) (rows.length+1) := by
  induction rows generalizing saved with
  | nil => exact one (collect_end f c saved)
  | cons b rows ih =>
    have h := thenRun (one (collect_bit f c b rows saved)) (ih (b :: saved))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (rows.length+1)] using h

private theorem restore_bit (f : TilingEqualityFlagsTM.Cfg) (c : TilingCheckStreamTM.Cfg)
    (b : Bool) (rows saved : List Bool) (ts : List TilingLocalTestTM.Test) :
    step (copyCfg .restore f c rows (b :: saved) ts) =
      some (copyCfg .restore f c (b :: rows) saved (.literal b :: ts)) := by identity_step

private theorem restore_end (f : TilingEqualityFlagsTM.Cfg) (c : TilingCheckStreamTM.Cfg)
    (rows : List Bool) (ts : List TilingLocalTestTM.Test) :
    step (copyCfg .restore f c rows [] ts) =
      some ⟨some (.stream .test), .inl {}, prepared f c rows [] ts⟩ := by identity_step

private theorem restore_run (f : TilingEqualityFlagsTM.Cfg) (c : TilingCheckStreamTM.Cfg) (rows saved : List Bool)
    (ts : List TilingLocalTestTM.Test) :
    RunsIn (copyCfg .restore f c rows saved ts)
      ⟨some (.stream .test), .inl {}, prepared f c (saved.reverse ++ rows) []
        (saved.reverse.map TilingLocalTestTM.Test.literal ++ ts)⟩ (saved.length + 1) := by
  induction saved generalizing rows ts with
  | nil => exact one (restore_end f c rows ts)
  | cons b saved ih =>
    have h := thenRun (one (restore_bit f c b rows saved ts)) (ih (b :: rows) (.literal b :: ts))
    simpa only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append, List.length_cons, Nat.add_comm 1 (saved.length+1)] using h

private theorem match_tapes (f : TilingEqualityFlagsTM.Cfg) (i : Nat) (ts : List TilingLocalTestTM.Test) :
    prepared f (TilingCheckStreamTM.start (fun _ => []) i []) (f.stk .rows) [] ts =
      tapes f (TilingCheckStreamTM.start (fun _ => []) i ts) := by
  funext k
  cases k with
  | flags k => cases k <;> rfl
  | stream k => cases k <;> rfl
  | saved => rfl

private theorem result_eq_identity {w d : Nat} (T : Instance w d) (tile : Fin d) :
    TilingCheckStreamTM.result (fun _ => []) (initialWire w)
        ((TilingPairRequestsTM.equalityFlags tile).map TilingLocalTestTM.Test.literal) =
      (List.finRange d).flatMap (fun j => TilingFormulaEncoding.checkTests T tile (identitySlot w d j)) := by
  unfold TilingPairRequestsTM.equalityFlags
  rw [← List.ofFn_comp', TilingCheckStreamTM.result_ofFn]
  apply List.flatMap_congr
  intro j _
  rw [TilingCheckStreamTM.template_eq_agree]
  have slot : (standardLayout w d).check.symm (identitySlot w d j) = .inl j :=
    (standardLayout w d).check.symm_apply_apply _
  have index : initialWire w + j.val = (w+w+1) + (Fintype.card (Feature w) + (identitySlot w d j).val) := by
    have eq : (identitySlot w d j).val = j.val := rfl
    rw [eq]
    unfold initialWire
    omega
  rw [index]
  unfold TilingFormulaEncoding.checkTests
  rw [slot]
  rfl

/-- Starting with only the unary tile counters and starting wire, emit the
entire identity prefix of the tile's check list on one finite machine. -/
theorem run_identity_checks {w d : Nat} (T : Instance w d) (tile : Fin d) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start tile.val (d-tile.val-1) (initialWire w))
        (some last) (timeBound d (initialWire w))) ∧ machine.step last = none ∧ last.stk (.stream .output) =
      (List.finRange d).flatMap (fun j => TilingFormulaEncoding.checkTests T tile (identitySlot w d j)) := by
  let f₀ := TilingEqualityFlagsTM.start tile.val (d-tile.val-1)
  let f := TilingEqualityFlagsTM.final tile.val (d-tile.val-1)
  let i := initialWire w
  let c := TilingCheckStreamTM.start (fun _ => []) i []
  let rows := TilingPairRequestsTM.equalityFlags tile
  let ts := rows.map TilingLocalTestTM.Test.literal
  let lastStream := TilingCheckStreamTM.final (fun _ => []) i ts
  have row_eq : f.stk .rows = rows := TilingEqualityFlagsTM.flags_eq_equalityFlags tile
  have a := StackPhaseLink.embed_run flagsPhase flags_injective (fun _ => rfl)
    (tapes f₀ c) TilingEqualityFlagsTM.instructions instructions (fun _ => rfl)
    (TilingEqualityFlagsTM.run_flags tile.val (d-tile.val-1)).1
  rw [image_flags, image_flags] at a
  have b : step ⟨some .afterFlags, .inr (some false), tapes f c⟩ =
      some (copyCfg .read f c rows [] []) := by
    have lay : tapes f c = prepared f c rows [] [] := by
      rw [← row_eq]
      exact (match_tapes f i []).symm
    rw [lay]
    rfl
  have p := collect_run f c rows []
  have q := restore_run f c [] rows.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at p q
  have lay : prepared f c rows [] ts = tapes f (TilingCheckStreamTM.start (fun _ => []) i ts) := by
    rw [← row_eq]
    exact match_tapes f i ts
  rw [lay] at q
  have r := StackPhaseLink.embed_run streamPhase stream_injective (fun _ => rfl)
    (tapes f c) TilingCheckStreamTM.instructions instructions (fun _ => rfl)
    (TilingCheckStreamTM.run_check_stream (fun _ => []) i ts).1
  rw [image_stream, image_stream] at r
  have done : step ⟨some .done, .inl {}, tapes f lastStream⟩ =
      some ⟨none, .inl {}, tapes f lastStream⟩ := rfl
  refine ⟨_, widen (thenRun a (thenRun (one b) (thenRun p (thenRun q (thenRun r (one done)))))) ?_,
    rfl, result_eq_identity T tile⟩
  have len : rows.length = d := by simp [rows, TilingPairRequestsTM.equalityFlags]
  have lenT : ts.length = d := by simp [ts, len]
  have steps := TilingCheckStreamTM.timeBound_polynomial (fun _ => []) i ts
  simp only [lenT, List.length_nil, Nat.add_zero] at steps
  unfold timeBound TilingEqualityFlagsTM.timeBound
  rw [len]
  have h : tile.val + (d-tile.val-1) + 2 = d+1 := by have h := tile.isLt; omega
  rw [h]
  dsimp only [i] at steps ⊢
  omega

end NPOracle.GridTiling.TilingIdentityChecksTM
