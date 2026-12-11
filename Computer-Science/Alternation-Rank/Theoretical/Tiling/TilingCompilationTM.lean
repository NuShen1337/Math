import Theoretical.Tiling.TilingCompilationTMModel
import Theoretical.Tiling.TilingSeedCompilerTM
import Theoretical.Tiling.TilingTileRowsBounds
import Theoretical.Tiling.TilingTilePayloadBounds
import Theoretical.Tiling.TilingRoleTM
import Theoretical.Tiling.TilingRoleCountTM
import Theoretical.Tiling.TilingRecordFrameTM
import Theoretical.Tiling.TilingSignTM
import Theoretical.Tiling.TilingOutputTM

namespace NPOracle.GridTiling.TilingCompilationTM

open Turing StateTransition ThresholdEncoding TilingTileSeedRecipe

noncomputable section

set_option maxRecDepth 4096

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (x y : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step x (some y) n)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩
private theorem thenRun {x y z : Cfg} {p q : Nat} (a : RunsIn x y p) (b : RunsIn y z q) : RunsIn x z (p+q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q x y (some z) a b⟩
private theorem widen {x y : Cfg} {p q : Nat} (a : RunsIn x y p) (h : p ≤ q) : RunsIn x y q := by
  obtain ⟨a⟩ := a
  exact ⟨⟨a.toEvalsTo, a.steps_le_m.trans h⟩⟩

private def blank : Tapes := fun _ => []

private theorem seed_injective : Function.Injective seedPhase.slot := by intro x y h; cases h; rfl
private def rowsDecode : Stack → Option TilingTileRowsTM.Stack
  | .seed (.seed k) => some (.seed k)
  | .seed (.prepared (.basis (.half .after))) => some .remaining
  | .seed (.raw (.parse .corner)) => some .untilCorner
  | .rows k => some k
  | _ => none

private theorem rowsDecode_slot (k : TilingTileRowsTM.Stack) : rowsDecode (rowsSlot k) = some k := by cases k <;> rfl

private theorem rows_injective : Function.Injective rowsPhase.slot := by
  intro x y h
  change rowsSlot x = rowsSlot y at h
  have q := congrArg rowsDecode h
  rw [rowsDecode_slot,rowsDecode_slot] at q
  exact Option.some.inj q
private theorem role_injective : Function.Injective rolePhase.slot := by
  intro x y h
  cases x with
  | count b =>
    cases b <;> cases y with
    | count b => cases b <;> simp_all [rolePhase,roleSlot,widthSlot,tileSlot,TilingSeedCompilerTM.prepSlot,TilingRuleInputTM.width]
    | _ => cases h
  | _ =>
    cases y with
    | count b => cases b <;> cases h
    | _ => cases h <;> rfl
private theorem arity_injective : Function.Injective arityPhase.slot := by
  intro x y h
  cases x <;> cases y <;> simp_all [arityPhase,aritySlot]
private theorem frame_injective : Function.Injective framePhase.slot := by
  intro x y h
  cases x with
  | counter k =>
    cases k <;> cases y with
    | counter j => cases j <;> simp_all [framePhase,frameSlot,tileSlot,TilingSeedCompilerTM.prepSlot]
    | _ => cases h
  | _ =>
    cases y with
    | counter k => cases k <;> cases h
    | _ => cases h <;> rfl
private theorem sign_injective : Function.Injective signPhase.slot := by
  intro x y h
  cases x <;> cases y <;> simp_all [signPhase,signSlot]
private theorem output_injective : Function.Injective outputPhase.slot := by
  intro x y h
  cases x with
  | field f =>
    cases f <;> cases y with
    | field g => cases g <;> simp_all [outputPhase,outputSlot]
    | _ => cases h
  | _ =>
    cases y with
    | field f => cases f <;> cases h
    | _ => cases h <;> rfl

private theorem initial (raw : List Bool) :
    StackPhaseLink.image seedPhase blank (initList TilingSeedCompilerTM.machine raw) = initList machine raw := by
  have h := StackPhaseLink.place_agrees seedPhase seed_injective blank (initList machine raw).stk
    (initList TilingSeedCompilerTM.machine raw).stk (fun k => by
      cases k with
      | raw k =>
        cases k with
        | parse k =>
          cases k with
          | header k => cases k <;> rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl) (fun k missing => by
      cases k with
      | seed k => exact False.elim (missing ⟨k,rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def seedTapes (f : TilingInputTM.Fields) : Tapes := StackPhaseLink.place seedPhase blank (TilingSeedCompilerTM.final f).stk

private theorem seeded_at (f : TilingInputTM.Fields) (k : TilingSeedCompilerTM.Stack) :
    seedTapes f (.seed k) = TilingSeedCompilerTM.seedBank f k := StackPhaseLink.place_here seedPhase seed_injective _ _ k

private theorem seeded_other (f : TilingInputTM.Fields) (k : Stack) (missing : ¬∃ i, Stack.seed i = k) :
    seedTapes f k = [] := StackPhaseLink.place_other seedPhase _ _ _ missing

private def rowsStart (f : TilingInputTM.Fields) (hc : f.corner < f.tiles) : TilingTileRowsTM.Cfg :=
  let I := TilingSeedCompilerTM.decoded f hc
  TilingTileRowsTM.start I.grid (TilingTileRowsTM.firstTile I.grid) (TilingSeedCompilerTM.canonicalWords f)

private theorem rows_input {raw : List Bool} {f : TilingInputTM.Fields} (parsed : TilingInputTM.read raw = some f) (hc : f.corner < f.tiles) :
    StackPhaseLink.place rowsPhase (seedTapes f) (rowsStart f hc).stk = seedTapes f := by
  apply StackPhaseLink.place_agrees rowsPhase rows_injective
  · intro k
    cases k with
    | seed k => exact (seeded_at f _).trans (TilingSeedCompilerTM.seed_at parsed hc k)
    | remaining => exact (seeded_at f _).trans (TilingSeedCompilerTM.seed_basis f (.half .after))
    | untilCorner => exact (seeded_at f _).trans (TilingSeedCompilerTM.seed_corner f)
    | _ =>
      refine seeded_other f _ ?_
      rintro ⟨k,h⟩
      cases h
  · intro _ _
    rfl

private def rowsTapes (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) : Tapes :=
  StackPhaseLink.place rowsPhase (seedTapes f) rows.stk

private theorem rows_at (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) (k : TilingTileRowsTM.Stack) :
    rowsTapes f rows (rowsSlot k) = StackPhaseLink.encodeTape rowsPhase k (rows.stk k) :=
  StackPhaseLink.place_here rowsPhase rows_injective _ _ k

private theorem rows_other (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) (k : Stack) (missing : ¬∃ i, rowsSlot i = k) :
    rowsTapes f rows k = seedTapes f k := StackPhaseLink.place_other rowsPhase _ _ _ missing

private def width (f : TilingInputTM.Fields) := (readNat f.side).size

private theorem role_input (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) :
    StackPhaseLink.place rolePhase (rowsTapes f rows) (TilingRoleTM.start (width f) f.tiles).stk = rowsTapes f rows := by
  apply StackPhaseLink.place_agrees rolePhase role_injective
  · intro k
    cases k with
    | count useTiles =>
      cases useTiles
      · refine (rows_other f rows widthSlot ?_).trans ((seeded_at f _).trans (TilingSeedCompilerTM.seed_basis f .width))
        rintro ⟨k,h⟩; cases k <;> cases h
      · refine (rows_other f rows tileSlot ?_).trans ((seeded_at f _).trans (TilingSeedCompilerTM.seed_basis f .tiles))
        rintro ⟨k,h⟩; cases k <;> cases h
    | _ =>
      refine (rows_other f rows _ ?_).trans (seeded_other f _ ?_)
      · rintro ⟨k,h⟩; cases k <;> cases h
      · simp [rolePhase,roleSlot]
  · intro _ _
    rfl

private def roleTapes (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) : Tapes :=
  StackPhaseLink.place rolePhase (rowsTapes f rows) (TilingRoleTM.final (width f) f.tiles).stk

private theorem role_at (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) (k : TilingRoleTM.Stack) :
    roleTapes f rows (roleSlot k) = StackPhaseLink.encodeTape rolePhase k ((TilingRoleTM.final (width f) f.tiles).stk k) :=
  StackPhaseLink.place_here rolePhase role_injective _ _ k

private theorem role_other (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) (k : Stack) (missing : ¬∃ i, roleSlot i = k) :
    roleTapes f rows k = rowsTapes f rows k := StackPhaseLink.place_other rolePhase _ _ _ missing

private theorem role_output (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) :
    roleTapes f rows (.role .output) = TilingSignWord.roles (width f) f.tiles := by
  exact (role_at f rows .output).trans (TilingSignWord.roles_eq_blocks _ _).symm

private theorem arity_input (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) :
    StackPhaseLink.place arityPhase (roleTapes f rows) (TilingRoleCountTM.start (TilingSignWord.roles (width f) f.tiles)).stk =
      roleTapes f rows := by
  apply StackPhaseLink.place_agrees arityPhase arity_injective
  · intro k
    cases k with
    | source => exact role_output f rows
    | _ =>
      refine (role_other f rows _ ?_).trans ((rows_other f rows _ ?_).trans (seeded_other f _ ?_))
      · rintro ⟨k,h⟩; cases k with | count b => cases b <;> cases h | _ => cases h
      · rintro ⟨k,h⟩; cases k <;> cases h
      · simp [arityPhase,aritySlot]
  · intro _ _
    rfl

private def arityTapes (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) : Tapes :=
  StackPhaseLink.place arityPhase (roleTapes f rows) (TilingRoleCountTM.final (TilingSignWord.roles (width f) f.tiles)).stk

private theorem arity_at (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) (k : TilingRoleCountTM.Stack) :
    arityTapes f rows (aritySlot k) = StackPhaseLink.encodeTape arityPhase k
      ((TilingRoleCountTM.final (TilingSignWord.roles (width f) f.tiles)).stk k) :=
  StackPhaseLink.place_here arityPhase arity_injective _ _ k

private theorem arity_other (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) (k : Stack) (missing : ¬∃ i, aritySlot i = k) :
    arityTapes f rows k = roleTapes f rows k := StackPhaseLink.place_other arityPhase _ _ _ missing

private def frameStart (f : TilingInputTM.Fields) (hc : f.corner < f.tiles) : TilingRecordFrameTM.Cfg :=
  let I := TilingSeedCompilerTM.decoded f hc
  TilingRecordFrameTM.start (width f+width f) (Fintype.card (Feature (width f))) (Fintype.card (Check f.tiles))
    (TilingRecordFrameTM.formulaRows I.grid)

private theorem frame_input (f : TilingInputTM.Fields) (hc : f.corner < f.tiles) (rows : TilingTileRowsTM.Cfg)
    (rowWord : rows.stk .output = (TilingRecordFrameTM.formulaRows (TilingSeedCompilerTM.decoded f hc).grid).flatMap
      TilingRecordFrameTM.Row.marked) :
    StackPhaseLink.place framePhase (arityTapes f rows) (frameStart f hc).stk = arityTapes f rows := by
  obtain ⟨_, _, sep, feats, checks⟩ := TilingRoleCountTM.run_role_arities (width f) f.tiles
  apply StackPhaseLink.place_agrees framePhase frame_injective
  · intro k
    cases k with
    | pending =>
      refine (arity_other f rows (.rows .output) ?_).trans ((role_other f rows (.rows .output) ?_).trans
        ((rows_at f rows .output).trans rowWord))
      · rintro ⟨k,h⟩; cases k <;> cases h
      · rintro ⟨k,h⟩; cases k with | count b => cases b <;> cases h | _ => cases h
    | counter c =>
      cases c with
      | tiles =>
        have h := (arity_other f rows tileSlot (by rintro ⟨k,h⟩; cases k <;> cases h)).trans (role_at f rows (.count true))
        change arityTapes f rows tileSlot = List.replicate (TilingRecordFrameTM.formulaRows (TilingSeedCompilerTM.decoded f hc).grid).length ()
        rw [show (TilingRecordFrameTM.formulaRows (TilingSeedCompilerTM.decoded f hc).grid).length = f.tiles by
          simp [TilingRecordFrameTM.formulaRows, TilingSeedCompilerTM.decoded, TilingInput.grid]]
        exact h
      | separator => exact (arity_at f rows (.count .separator)).trans sep
      | features => exact (arity_at f rows (.count .features)).trans feats
      | checks => exact (arity_at f rows (.count .checks)).trans checks
    | _ =>
      refine (arity_other f rows _ ?_).trans ((role_other f rows _ ?_).trans ((rows_other f rows _ ?_).trans (seeded_other f _ ?_)))
      · rintro ⟨k,h⟩; cases k <;> cases h
      · rintro ⟨k,h⟩; cases k with | count b => cases b <;> cases h | _ => cases h
      · rintro ⟨k,h⟩; cases k <;> cases h
      · simp [framePhase,frameSlot]
  · intro _ _
    rfl

private def frameTapes (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) (framed : TilingRecordFrameTM.Cfg) : Tapes :=
  StackPhaseLink.place framePhase (arityTapes f rows) framed.stk

private theorem frame_at (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) (framed : TilingRecordFrameTM.Cfg)
    (k : TilingRecordFrameTM.Stack) : frameTapes f rows framed (frameSlot k) = StackPhaseLink.encodeTape framePhase k (framed.stk k) :=
  StackPhaseLink.place_here framePhase frame_injective _ _ k

private theorem frame_other (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) (framed : TilingRecordFrameTM.Cfg)
    (k : Stack) (missing : ¬∃ i, frameSlot i = k) : frameTapes f rows framed k = arityTapes f rows k :=
  StackPhaseLink.place_other framePhase _ _ _ missing

private def signStart (f : TilingInputTM.Fields) : TilingSignTM.Cfg :=
  initList TilingSignTM.machine (TilingSignWord.roles (width f) f.tiles)

private theorem sign_input (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) (framed : TilingRecordFrameTM.Cfg) :
    StackPhaseLink.place signPhase (frameTapes f rows framed) (signStart f).stk = frameTapes f rows framed := by
  apply StackPhaseLink.place_agrees signPhase sign_injective
  · intro k
    cases k with
    | pending =>
      refine (frame_other f rows framed (.role .output) ?_).trans (arity_at f rows .source)
      rintro ⟨k,h⟩; cases k with | counter c => cases c <;> cases h | _ => cases h
    | _ =>
      refine (frame_other f rows framed _ ?_).trans ((arity_other f rows _ ?_).trans
        ((role_other f rows _ ?_).trans ((rows_other f rows _ ?_).trans (seeded_other f _ ?_))))
      · rintro ⟨k,h⟩; cases k with | counter c => cases c <;> cases h | _ => cases h
      · rintro ⟨k,h⟩; cases k <;> cases h
      · rintro ⟨k,h⟩; cases k with | count b => cases b <;> cases h | _ => cases h
      · rintro ⟨k,h⟩; cases k <;> cases h
      · simp [signPhase,signSlot]
  · intro _ _
    rfl

private def signTapes (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) (framed : TilingRecordFrameTM.Cfg)
    (signed : TilingSignTM.Cfg) : Tapes := StackPhaseLink.place signPhase (frameTapes f rows framed) signed.stk

private theorem sign_at (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) (framed : TilingRecordFrameTM.Cfg)
    (signed : TilingSignTM.Cfg) (k : TilingSignTM.Stack) :
    signTapes f rows framed signed (signSlot k) = StackPhaseLink.encodeTape signPhase k (signed.stk k) :=
  StackPhaseLink.place_here signPhase sign_injective _ _ k

private theorem sign_other (f : TilingInputTM.Fields) (rows : TilingTileRowsTM.Cfg) (framed : TilingRecordFrameTM.Cfg)
    (signed : TilingSignTM.Cfg) (k : Stack) (missing : ¬∃ i, signSlot i = k) :
    signTapes f rows framed signed k = frameTapes f rows framed k := StackPhaseLink.place_other signPhase _ _ _ missing

private def outputStart (f : TilingInputTM.Fields) (hc : f.corner < f.tiles) : TilingOutputTM.Cfg :=
  let I := TilingSeedCompilerTM.decoded f hc
  TilingOutputTM.start (queryCount (width f) f.tiles) (TilingSignWord.planes (TilingSignWord.roles (width f) f.tiles))
    (TilingFormulaEncoding.formula I.grid) (encodeNat (2*(I.side*I.side)))

private theorem output_input (f : TilingInputTM.Fields) (hc : f.corner < f.tiles) (rows : TilingTileRowsTM.Cfg)
    (framed : TilingRecordFrameTM.Cfg) (signed : TilingSignTM.Cfg)
    (formula : framed.stk .output = TilingFormulaEncoding.formula (TilingSeedCompilerTM.decoded f hc).grid)
    (signs : signed.stk .output = TilingSignWord.planes (TilingSignWord.roles (width f) f.tiles)) :
    StackPhaseLink.place outputPhase (signTapes f rows framed signed) (outputStart f hc).stk = signTapes f rows framed signed := by
  apply StackPhaseLink.place_agrees outputPhase output_injective
  · intro k
    cases k with
    | queries =>
      refine (sign_other f rows framed signed (.role .queries) ?_).trans ((frame_other f rows framed (.role .queries) ?_).trans
        ((arity_other f rows (.role .queries) ?_).trans ((role_at f rows .queries).trans ?_)))
      · rintro ⟨k,h⟩; cases k <;> cases h
      · rintro ⟨k,h⟩; cases k with | counter c => cases c <;> cases h | _ => cases h
      · rintro ⟨k,h⟩; cases k <;> cases h
      · exact (TilingRoleTM.run_roles (width f) f.tiles).2.2.2
    | field k =>
      cases k with
      | signs => exact (sign_at f rows framed signed .output).trans signs
      | formula =>
        refine (sign_other f rows framed signed (.frame .output) ?_).trans ((frame_at f rows framed .output).trans formula)
        rintro ⟨k,h⟩; cases k <;> cases h
      | threshold =>
        let t := Stack.seed (.raw (.arithmetic .threshold))
        refine (sign_other f rows framed signed t ?_).trans ((frame_other f rows framed t ?_).trans
          ((arity_other f rows t ?_).trans ((role_other f rows t ?_).trans ((rows_other f rows t ?_).trans
            ((seeded_at f _).trans (TilingSeedCompilerTM.seed_threshold f))))))
        · rintro ⟨k,h⟩; change signSlot k = .seed (.raw (.arithmetic .threshold)) at h; cases k <;> cases h
        · rintro ⟨k,h⟩; change frameSlot k = .seed (.raw (.arithmetic .threshold)) at h
          cases k with | counter c => cases c <;> cases h | _ => cases h
        · rintro ⟨k,h⟩; change aritySlot k = .seed (.raw (.arithmetic .threshold)) at h; cases k <;> cases h
        · rintro ⟨k,h⟩; change roleSlot k = .seed (.raw (.arithmetic .threshold)) at h
          cases k with | count b => cases b <;> cases h | _ => cases h
        · rintro ⟨k,h⟩; change rowsSlot k = .seed (.raw (.arithmetic .threshold)) at h; cases k <;> cases h
    | _ =>
      refine (sign_other f rows framed signed _ ?_).trans ((frame_other f rows framed _ ?_).trans
        ((arity_other f rows _ ?_).trans ((role_other f rows _ ?_).trans ((rows_other f rows _ ?_).trans (seeded_other f _ ?_)))))
      · rintro ⟨k,h⟩; cases k <;> cases h
      · rintro ⟨k,h⟩; cases k with | counter c => cases c <;> cases h | _ => cases h
      · rintro ⟨k,h⟩; cases k <;> cases h
      · rintro ⟨k,h⟩; cases k with | count b => cases b <;> cases h | _ => cases h
      · rintro ⟨k,h⟩; cases k <;> cases h
      · simp [outputPhase,outputSlot]
  · intro _ _
    rfl

private theorem packed_clock (n seedCoef rowsCoef roles signs arity frame emit : Nat)
    (layout : roles+signs ≤ 16800*(n+1)^4) (counters : arity ≤ 52*(n+1)^2)
    (frames : frame ≤ 20008*(n+1)^7) (output : emit ≤ 5002*(n+1)^7) :
    seedCoef*(n+1)^2+1+rowsCoef*(n+1)^8+(1+roles+1+arity+1+frame)+(1+signs+1+emit+1) ≤
      (seedCoef+rowsCoef+100000)*(n+1)^8 := by
  calc
    _ = seedCoef*(n+1)^2+rowsCoef*(n+1)^8+(roles+signs)+arity+frame+emit+7 := by omega
    _ ≤ seedCoef*(n+1)^2+rowsCoef*(n+1)^8+16800*(n+1)^4+52*(n+1)^2+20008*(n+1)^7+5002*(n+1)^7+7 := by gcongr
    _ ≤ _ := by ring_nf; omega

private theorem malformed_clock (n seedCoef rowsCoef : Nat) :
    seedCoef*(n+1)^2+1 ≤ (seedCoef+rowsCoef+100000)*(n+1)^8 := by ring_nf; omega

private theorem formula_length {w d : Nat} (T : Instance w d) :
    (TilingFormulaEncoding.formula T).length ≤ (encodeGlobalTiling T).length := by
  rw [TilingFormulaEncoding.encode_reduction_fields]
  simp only [TilingFormulaEncoding.circuit,List.length_append]
  omega

private theorem degree_up (n e : Nat) : 1 ≤ (n+1)^e :=
  Nat.succ_le_of_lt (Nat.pow_pos (by omega))

private def frameElapsed (f : TilingInputTM.Fields) (hc : f.corner < f.tiles) : Nat :=
  1+TilingRoleTM.timeBound (width f) f.tiles+1+TilingRoleCountTM.timeBound (queryCount (width f) f.tiles)+1+
    8*((TilingFormulaEncoding.formula (TilingSeedCompilerTM.decoded f hc).grid).length+1)

private def outputElapsed (f : TilingInputTM.Fields) (hc : f.corner < f.tiles) : Nat :=
  1+TilingSignTM.timeBound (queryCount (width f) f.tiles)+1+ (2*(encodeGlobalTiling (TilingSeedCompilerTM.decoded f hc).grid).length+2)+1

private theorem through_frames (f : TilingInputTM.Fields) (hc : f.corner < f.tiles) (rows : TilingTileRowsTM.Cfg)
    (rowsStopped : rows.l = none)
    (rowsExact : rows.stk .output = (TilingRecordFrameTM.formulaRows (TilingSeedCompilerTM.decoded f hc).grid).flatMap
      TilingRecordFrameTM.Row.marked) :
    ∃ framed : TilingRecordFrameTM.Cfg,
      RunsIn (StackPhaseLink.image rowsPhase (seedTapes f) rows) (StackPhaseLink.image framePhase (arityTapes f rows) framed)
        (frameElapsed f hc) ∧ framed.l = none ∧
      framed.stk .output = TilingFormulaEncoding.formula (TilingSeedCompilerTM.decoded f hc).grid := by
  let T := (TilingSeedCompilerTM.decoded f hc).grid
  let w := width f
  let d := f.tiles
  have toRole : step (StackPhaseLink.image rowsPhase (seedTapes f) rows) =
      some (StackPhaseLink.image rolePhase (rowsTapes f rows) (TilingRoleTM.start w d)) := by
    unfold StackPhaseLink.image
    rw [rowsStopped, role_input]
    rfl
  have roleRun := StackPhaseLink.embed_run rolePhase role_injective (fun _ => rfl) (rowsTapes f rows)
    TilingRoleTM.instructions instructions (fun _ => rfl) (TilingRoleTM.run_roles w d).1
  have toArity : step (StackPhaseLink.image rolePhase (rowsTapes f rows) (TilingRoleTM.final w d)) =
      some (StackPhaseLink.image arityPhase (roleTapes f rows) (TilingRoleCountTM.start (TilingSignWord.roles w d))) := by
    unfold StackPhaseLink.image
    rw [arity_input]
    rfl
  have arityRun := StackPhaseLink.embed_run arityPhase arity_injective (fun _ => rfl) (roleTapes f rows)
    TilingRoleCountTM.instructions instructions (fun _ => rfl) (TilingRoleCountTM.run_role_arities w d).1
  have toFrame : step (StackPhaseLink.image arityPhase (roleTapes f rows) (TilingRoleCountTM.final (TilingSignWord.roles w d))) =
      some (StackPhaseLink.image framePhase (arityTapes f rows) (frameStart f hc)) := by
    unfold StackPhaseLink.image
    rw [frame_input f hc rows rowsExact]
    rfl
  obtain ⟨framed, generateFrames, frameHalt, frameExact⟩ := TilingRecordFrameTM.run_formula_frames T
  change TilingRecordFrameTM.Cfg at framed
  have frameStopped : framed.l = none := by
    obtain ⟨l,r,s⟩ := framed
    cases l with | none => rfl | some l => cases frameHalt
  have frameRun := StackPhaseLink.embed_run framePhase frame_injective (fun _ => rfl) (arityTapes f rows)
    TilingRecordFrameTM.instructions instructions (fun _ => rfl) generateFrames
  have run := thenRun (thenRun (thenRun (thenRun (thenRun (one toRole) roleRun) (one toArity)) arityRun) (one toFrame)) frameRun
  exact ⟨framed, run, frameStopped, frameExact⟩

private theorem through_output (f : TilingInputTM.Fields) (hc : f.corner < f.tiles) (rows : TilingTileRowsTM.Cfg)
    (framed : TilingRecordFrameTM.Cfg) (frameStopped : framed.l = none)
    (frameExact : framed.stk .output = TilingFormulaEncoding.formula (TilingSeedCompilerTM.decoded f hc).grid) :
    ∃ last : Cfg, RunsIn (StackPhaseLink.image framePhase (arityTapes f rows) framed) last (outputElapsed f hc) ∧
      step last = none ∧ last.stk (.output .output) = encodeGlobalTiling (TilingSeedCompilerTM.decoded f hc).grid := by
  let T := (TilingSeedCompilerTM.decoded f hc).grid
  let w := width f
  let d := f.tiles
  have toSign : step (StackPhaseLink.image framePhase (arityTapes f rows) framed) =
      some (StackPhaseLink.image signPhase (frameTapes f rows framed) (signStart f)) := by
    unfold StackPhaseLink.image
    rw [frameStopped, sign_input]
    rfl
  obtain ⟨signed, generateSigns, signHalt, signExact⟩ := TilingSignTM.run_tiling_sign_writer w d
  change TilingSignTM.Cfg at signed
  have signStopped : signed.l = none := by
    obtain ⟨l,r,s⟩ := signed
    cases l with | none => rfl | some l => cases signHalt
  have signs : signed.stk .output = TilingSignWord.planes (TilingSignWord.roles w d) :=
    signExact.trans (TilingSignWord.planes_encode w d).symm
  have signRun := StackPhaseLink.embed_run signPhase sign_injective (fun _ => rfl) (frameTapes f rows framed)
    TilingSignTM.instructions instructions (fun _ => rfl) generateSigns
  have toOutput : step (StackPhaseLink.image signPhase (frameTapes f rows framed) signed) =
      some (StackPhaseLink.image outputPhase (signTapes f rows framed signed) (outputStart f hc)) := by
    unfold StackPhaseLink.image
    rw [signStopped, output_input f hc rows framed signed frameExact signs]
    rfl
  let emitted := TilingOutputTM.final (queryCount w d) (TilingSignWord.planes (TilingSignWord.roles w d))
    (TilingFormulaEncoding.formula T) (encodeNat (2*(T.side*T.side)))
  obtain ⟨generateOutput, _, outputExact⟩ := TilingOutputTM.run_tiling_output T
  have outputRun := StackPhaseLink.embed_run outputPhase output_injective (fun _ => rfl) (signTapes f rows framed signed)
    TilingOutputTM.instructions instructions (fun _ => rfl) generateOutput
  let last : Cfg := ⟨none, .output TilingOutputTM.clear,
    StackPhaseLink.place outputPhase (signTapes f rows framed signed) emitted.stk⟩
  have finish : step (StackPhaseLink.image outputPhase (signTapes f rows framed signed) emitted) = some last := rfl
  have run := thenRun (thenRun (thenRun (thenRun (one toSign) signRun) (one toOutput)) outputRun) (one finish)
  have result : last.stk (.output .output) = encodeGlobalTiling T :=
    (StackPhaseLink.place_here outputPhase output_injective _ _ .output).trans outputExact
  exact ⟨last, run, rfl, result⟩

private theorem full_clock (f : TilingInputTM.Fields) (hc : f.corner < f.tiles) (n rate : Nat)
    (hw : width f ≤ n) (hd : f.tiles ≤ n)
    (size : (encodeGlobalTiling (TilingSeedCompilerTM.decoded f hc).grid).length ≤ 2500*(n+1)^7) :
    TilingSeedCompilerTM.timeBound n+1+TilingTileRowsTM.rowsClockCoefficient rate*(n+1)^8+
      frameElapsed f hc + outputElapsed f hc ≤ (seedCoefficient+TilingTileRowsTM.rowsClockCoefficient rate+100000)*(n+1)^8 := by
  let T := (TilingSeedCompilerTM.decoded f hc).grid
  let w := width f
  let d := f.tiles
  have graph : TilingRoleTM.timeBound w d + TilingSignTM.timeBound (queryCount w d) ≤ 16800*(n+1)^4 := by
    have le : w+d+1 ≤ 2*(n+1) := by omega
    refine (TilingSignTM.graph_stage_clock w d).trans ((Nat.mul_le_mul_left 1050 (Nat.pow_le_pow_left le 4)).trans ?_)
    ring_nf
    omega
  have counts : TilingRoleCountTM.timeBound (queryCount w d) ≤ 52*(n+1)^2 := by
    rw [TilingRoleCountTM.timeBound, query_count]
    calc
      2*(10*w+6+d+4*d^2+1) ≤ 2*(10*n+6+n+4*n^2+1) := by gcongr
      _ ≤ _ := by ring_nf; omega
  have frameTime : 8*((TilingFormulaEncoding.formula T).length+1) ≤ 20008*(n+1)^7 := by
    have l := (formula_length T).trans size
    have one := degree_up n 7
    omega
  have emitTime : 2*(encodeGlobalTiling T).length+2 ≤ 5002*(n+1)^7 := by
    have l : (encodeGlobalTiling T).length ≤ 2500*(n+1)^7 := size
    have one := degree_up n 7
    omega
  exact packed_clock n seedCoefficient (TilingTileRowsTM.rowsClockCoefficient rate) _ _ _ _ _ graph counts frameTime emitTime


private theorem raw_metadata (raw : List Bool) (f : TilingInputTM.Fields) (parsed : TilingInputTM.read raw = some f)
    (hc : f.corner < f.tiles) :
    reduceTilingGlobal raw = encodeGlobalTiling (TilingSeedCompilerTM.decoded f hc).grid ∧ width f ≤ raw.length ∧
      f.tiles ≤ raw.length ∧ (encodeGlobalTiling (TilingSeedCompilerTM.decoded f hc).grid).length ≤ 2500*(raw.length+1)^7 := by
  have ⟨_, _, hd, hside⟩ := parsed_fields_bounds parsed
  let I := TilingSeedCompilerTM.decoded f hc
  let T := I.grid
  let n := raw.length
  let w := width f
  have hi : readTilingInput raw = some I := by
    rw [← TilingInputTM.read_refines, parsed]
    simp [I,TilingSeedCompilerTM.decoded,TilingInputTM.Fields.toInput,hc]
  have encoding : reduceTilingGlobal raw = encodeGlobalTiling T := by simp [reduceTilingGlobal, hi,T]
  have size : (encodeGlobalTiling T).length ≤ 2500*(n+1)^7 := by
    rw [← encoding]
    exact global_output_length_polynomial raw
  have hWidth := BinaryWord.trim_length f.side
  rw [BinaryWord.trim_eq_encode, encodeNat_length] at hWidth
  have hw : w ≤ n := hWidth.trans hside
  exact ⟨encoding,hw,hd,size⟩

private theorem through_rows (raw : List Bool) (f : TilingInputTM.Fields) (parsed : TilingInputTM.read raw = some f)
    (hc : f.corner < f.tiles) (rate : Nat) (hw : width f ≤ raw.length) (hd : f.tiles ≤ raw.length)
    (size : (encodeGlobalTiling (TilingSeedCompilerTM.decoded f hc).grid).length ≤ 2500*(raw.length+1)^7)
    (tileClock : ∀ tile, TilingTilePayloadTM.timeBound (TilingSeedCompilerTM.decoded f hc).grid tile ≤ rate*(raw.length+1)^7) :
    ∃ rows : TilingTileRowsTM.Cfg, RunsIn (initList machine raw) (StackPhaseLink.image rowsPhase (seedTapes f) rows)
        (TilingSeedCompilerTM.timeBound raw.length+1+TilingTileRowsTM.rowsClockCoefficient rate*(raw.length+1)^8) ∧
      rows.l = none ∧ rows.stk .output = (TilingRecordFrameTM.formulaRows (TilingSeedCompilerTM.decoded f hc).grid).flatMap
        TilingRecordFrameTM.Row.marked := by
  let I := TilingSeedCompilerTM.decoded f hc
  let T := I.grid
  let words := TilingSeedCompilerTM.canonicalWords f
  let w := width f
  have hs : readNat (words .side) = T.side := by
    change readNat (TilingSeedCompilerTM.canonicalWords f .side) = T.side
    rw [TilingSeedCompilerTM.canonical_eq_arithmetic, TilingLegalTM.arithmeticWords_side]
    rfl
  have hp : readNat (words .previous) = T.side-1 := by
    change readNat (TilingSeedCompilerTM.canonicalWords f .previous) = T.side-1
    rw [TilingSeedCompilerTM.canonical_eq_arithmetic, TilingLegalTM.arithmeticWords_previous]
    rfl
  have hone (pos : 0 < w) : readNat (words .one) = 1 := by
    change readNat (TilingSeedCompilerTM.canonicalWords f .one) = 1
    rw [TilingSeedCompilerTM.canonical_eq_arithmetic]
    exact TilingLegalTM.arithmeticWords_one f.side pos
  have seedRun := StackPhaseLink.embed_run seedPhase seed_injective (fun _ => rfl) blank
    TilingSeedCompilerTM.instructions instructions (fun _ => rfl) (TilingSeedCompilerTM.run_seed_compiler raw f parsed)
  rw [initial] at seedRun
  have toRows : step (StackPhaseLink.image seedPhase blank (TilingSeedCompilerTM.final f)) =
      some (StackPhaseLink.image rowsPhase (seedTapes f) (rowsStart f hc)) := by
    unfold StackPhaseLink.image
    rw [rows_input parsed hc]
    rfl
  obtain ⟨rows, generateRows, rowsHalt, rowsExact⟩ := TilingTileRowsTM.run_tile_rows_polynomial T words
    (TilingSeedCompilerTM.canonical_width f) hs hp hone hw hd size rate tileClock
  change TilingTileRowsTM.Cfg at rows
  have rowsStopped : rows.l = none := by
    obtain ⟨l,r,s⟩ := rows
    cases l with | none => rfl | some l => cases rowsHalt
  have rowsRun := StackPhaseLink.embed_run rowsPhase rows_injective (fun _ => rfl) (seedTapes f)
    TilingTileRowsTM.instructions instructions (fun _ => rfl) generateRows
  exact ⟨rows,thenRun (thenRun seedRun (one toRows)) rowsRun,rowsStopped,rowsExact⟩

private theorem run_good_at (raw : List Bool) (f : TilingInputTM.Fields) (parsed : TilingInputTM.read raw = some f)
    (hc : f.corner < f.tiles) (rate : Nat)
    (tileClock : ∀ tile, TilingTilePayloadTM.timeBound (TilingSeedCompilerTM.decoded f hc).grid tile ≤ rate*(raw.length+1)^7) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine raw) (some c)
          ((seedCoefficient+TilingTileRowsTM.rowsClockCoefficient rate+100000)*(raw.length+1)^8)) ∧
      machine.step c = none ∧ c.stk (.output .output) = reduceTilingGlobal raw := by
  obtain ⟨encoding,hw,hd,size⟩ := raw_metadata raw f parsed hc
  obtain ⟨rows,front,rowsStopped,rowsExact⟩ := through_rows raw f parsed hc rate hw hd size tileClock
  obtain ⟨framed, frames, frameStopped, frameExact⟩ := through_frames f hc rows rowsStopped rowsExact
  obtain ⟨last, output, stopped, outputExact⟩ := through_output f hc rows framed frameStopped frameExact
  exact ⟨last, widen (thenRun (thenRun front frames) output) (full_clock f hc raw.length rate hw hd size), stopped,
    outputExact.trans encoding.symm⟩

private theorem run_bad_at (raw : List Bool) (bad : TilingInputTM.read raw = none) (rate : Nat) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine raw) (some c) (timeBoundAt rate raw.length)) ∧
      machine.step c = none ∧ c.stk (.output .output) = reduceTilingGlobal raw := by
  obtain ⟨r, rrun, halted, p, reg⟩ := TilingSeedCompilerTM.run_invalid_seed raw bad
  change TilingSeedCompilerTM.Cfg at r
  have stop : r.l = none := by
    obtain ⟨l,v,s⟩ := r
    cases l with | none => rfl | some l => cases halted
  let rejected : Cfg := ⟨none,.seed r.var,StackPhaseLink.place seedPhase blank r.stk⟩
  have endStep : step (StackPhaseLink.image seedPhase blank r) = some rejected := by
    unfold StackPhaseLink.image rejected
    rw [stop,reg]
    rfl
  have run := StackPhaseLink.embed_run seedPhase seed_injective (fun _ => rfl) blank
    TilingSeedCompilerTM.instructions instructions (fun _ => rfl) rrun
  rw [initial] at run
  have empty : rejected.stk (.output .output) = [] := StackPhaseLink.place_other seedPhase blank r.stk _ (by simp [seedPhase])
  have no : readTilingInput raw = none := by rw [← TilingInputTM.read_refines,bad]; rfl
  refine ⟨rejected,widen (thenRun run (one endStep)) ?_,rfl,?_⟩
  · exact malformed_clock raw.length seedCoefficient (TilingTileRowsTM.rowsClockCoefficient rate)
  · rw [empty,reduceTilingGlobal,no]

/-- The original four-matching reduction is computed by this one finite
machine on every input string. The clock is polynomial in the raw length. -/
theorem run_compilation_at (rate : Nat) (certified : TileClockCertificate rate) (raw : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine raw) (some c) (timeBoundAt rate raw.length)) ∧
      machine.step c = none ∧ c.stk (.output .output) = reduceTilingGlobal raw := by
  cases parsed : TilingInputTM.read raw with
  | none => exact run_bad_at raw parsed rate
  | some f =>
    have hc := (parsed_fields_bounds parsed).1
    obtain ⟨_,hw,hd,size⟩ := raw_metadata raw f parsed hc
    exact run_good_at raw f parsed hc rate (fun tile => certified (TilingSeedCompilerTM.decoded f hc).grid tile hw hd size)

/-- The finite polynomial-time compiler witnesses the tiling reduction to
the original `ALT_bin` threshold wire language. -/
theorem run_reduction_at (rate : Nat) (certified : TileClockCertificate rate) (raw : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine raw) (some c) (timeBoundAt rate raw.length)) ∧
      machine.step c = none ∧ (GlobalRankEncoding.Language (c.stk (.output .output)) ↔ TilingLanguage raw) := by
  obtain ⟨c, r, stop, out⟩ := run_compilation_at rate certified raw
  refine ⟨c,r,stop,?_⟩
  rw [out]
  exact (reduceTilingGlobal_correct raw).1

/-- In a valid run, the four fields are present together before the output
assembler consumes any of them. The prefix fits the full compiler clock. -/
theorem run_fields_at (rate : Nat) (certified : TileClockCertificate rate)
    {raw : List Bool} {I : TilingInput} (decoded : readTilingInput raw = some I) :
    ∃ c : Cfg, Nonempty (EvalsToInTime machine.step (initList machine raw) (some c) (timeBoundAt rate raw.length)) ∧
      c.l = some .enterOutput ∧
      c.stk (.role .queries) = List.replicate (queryCount I.side.size I.tiles) () ∧
      c.stk (.sign .output) = TilingSignWord.planes (TilingSignWord.roles I.side.size I.tiles) ∧
      c.stk (.frame .output) = TilingFormulaEncoding.formula I.grid ∧
      c.stk (.seed (.raw (.arithmetic .threshold))) = encodeNat (2*(I.side*I.side)) := by
  cases parsed : TilingInputTM.read raw with
  | none =>
    rw [← TilingInputTM.read_refines, parsed] at decoded
    cases decoded
  | some f =>
    have hc := (parsed_fields_bounds parsed).1
    have same : TilingSeedCompilerTM.decoded f hc = I := by
      rw [← TilingInputTM.read_refines, parsed] at decoded
      exact Option.some.inj (by simpa [TilingSeedCompilerTM.decoded,TilingInputTM.Fields.toInput,hc] using decoded)
    subst I
    obtain ⟨_,hw,hd,size⟩ := raw_metadata raw f parsed hc
    obtain ⟨rows,front,rowsStopped,rowsExact⟩ := through_rows raw f parsed hc rate hw hd size
      (fun tile => certified (TilingSeedCompilerTM.decoded f hc).grid tile hw hd size)
    obtain ⟨framed, frames, frameStopped, frameExact⟩ := through_frames f hc rows rowsStopped rowsExact
    have toSign : step (StackPhaseLink.image framePhase (arityTapes f rows) framed) =
        some (StackPhaseLink.image signPhase (frameTapes f rows framed) (signStart f)) := by
      unfold StackPhaseLink.image
      rw [frameStopped, sign_input]
      rfl
    obtain ⟨signed, generateSigns, signHalt, signExact⟩ := TilingSignTM.run_tiling_sign_writer (width f) f.tiles
    change TilingSignTM.Cfg at signed
    have signStopped : signed.l = none := by
      obtain ⟨l,r,s⟩ := signed
      cases l with | none => rfl | some l => cases signHalt
    have signs := signExact.trans (TilingSignWord.planes_encode (width f) f.tiles).symm
    have signRun := StackPhaseLink.embed_run signPhase sign_injective (fun _ => rfl) (frameTapes f rows framed)
      TilingSignTM.instructions instructions (fun _ => rfl) generateSigns
    let c := StackPhaseLink.image signPhase (frameTapes f rows framed) signed
    have target : c.l = some .enterOutput := by
      show some (signed.l.elim Label.enterOutput _) = _
      rw [signStopped]
      rfl
    have fields := output_input f hc rows framed signed frameExact signs
    have tape (k : TilingOutputTM.Stack) :
        c.stk (outputPhase.slot k) = StackPhaseLink.encodeTape outputPhase k ((outputStart f hc).stk k) :=
      (congrFun fields (outputPhase.slot k)).symm.trans (StackPhaseLink.place_here outputPhase output_injective _ _ k)
    have clock := full_clock f hc raw.length rate hw hd size
    unfold outputElapsed at clock
    have run := thenRun (thenRun front frames) (thenRun (one toSign) signRun)
    exact ⟨c, widen run (by unfold timeBoundAt; omega), target, tape .queries, tape (.field .signs),
      tape (.field .formula), tape (.field .threshold)⟩

end

end NPOracle.GridTiling.TilingCompilationTM
