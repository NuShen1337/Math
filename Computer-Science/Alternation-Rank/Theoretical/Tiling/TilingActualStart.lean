import Theoretical.Tiling.TilingActualStartModel
import Theoretical.Tiling.TilingCompilationTM
import Theoretical.Tiling.TilingSeedCompilerTM

namespace NPOracle.GridTiling.TilingActualStart

open Turing StateTransition TilingCompilationTM

noncomputable section

private theorem iterated_closed {A : Type} (f : A → Option A) (closed : A → Prop)
    (stay : ∀ {a b}, closed a → f a = some b → closed b)
    (n : Nat) {a b : A} (ha : closed a) (run : (flip bind f)^[n] (some a) = some b) :
    closed b := by
  induction n generalizing a with
  | zero =>
    change some a = some b at run
    exact (Option.some.inj run) ▸ ha
  | succ n ih =>
    rw [Function.iterate_succ_apply] at run
    change (flip bind f)^[n] (f a) = some b at run
    cases move : f a with
    | none =>
      have stuck : (flip bind f)^[n] (none : Option A) = none :=
        Function.iterate_fixed (f := flip bind f) (x := none) rfl n
      rw [move, stuck] at run
      cases run
    | some next => exact ih (stay ha move) (by simpa only [move] using run)

private theorem keep_prefix {A : Type} (f g : A → Option A) (cut closed : A → Prop)
    (agree : ∀ a, ¬ cut a → f a = g a)
    (leave : ∀ {a b}, cut a → f a = some b → closed b)
    (stay : ∀ {a b}, closed a → f a = some b → closed b)
    (n : Nat) {a b : A} (last : ¬ closed b) (run : (flip bind f)^[n] (some a) = some b) :
    (flip bind g)^[n] (some a) = some b := by
  induction n generalizing a with
  | zero => simpa only [Function.iterate_zero, id_eq] using run
  | succ n ih =>
    rw [Function.iterate_succ_apply] at run ⊢
    change (flip bind f)^[n] (f a) = some b at run
    change (flip bind g)^[n] (g a) = some b
    cases move : f a with
    | none =>
      have stuck : (flip bind f)^[n] (none : Option A) = none :=
        Function.iterate_fixed (f := flip bind f) (x := none) rfl n
      rw [move, stuck] at run
      cases run
    | some next =>
      rw [move] at run
      have noCut : ¬ cut a := fun h => last (iterated_closed f closed stay n (leave h move) run)
      rw [← agree a noCut, move]
      exact ih run

private def passedOutput (c : Cfg) : Prop :=
  (∃ (tapes : Tapes) (q : TilingOutputTM.Cfg), c = StackPhaseLink.image outputPhase tapes q) ∨
    (c.l = none ∧ ∃ r, c.var = .output r)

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

private theorem step_map {K L R : Type} [DecidableEq K] {A : K → Type}
    (code : L → TM2.Stmt A L R) (c : TM2.Cfg A L R) :
    TM2.step code c = Option.map (fun l => TM2.stepAux (code l) c.var c.stk) c.l := by
  obtain ⟨l,r,t⟩ := c
  cases l <;> rfl

private theorem leave_prepared {a b : Cfg} (atOutput : a.l = some .enterOutput)
    (move : TilingCompilationTM.machine.step a = some b) : passedOutput b := by
  let localTape (k : TilingOutputTM.Stack) : List (TilingOutputTM.Alphabet k) :=
    cast (congrArg List (outputPhase.alphabet k)).symm (a.stk (outputPhase.slot k))
  let localConfig : TilingOutputTM.Cfg := ⟨some .queries,TilingOutputTM.clear,localTape⟩
  have preserve := StackPhaseLink.place_agrees outputPhase output_injective a.stk a.stk localTape
    (fun k => by simp [StackPhaseLink.encodeTape, localTape]) (fun _ _ => rfl)
  left
  refine ⟨a.stk,localConfig,?_⟩
  change TM2.step TilingCompilationTM.instructions a = some b at move
  rw [step_map, atOutput] at move
  change some (⟨some (.output .queries),.output TilingOutputTM.clear,a.stk⟩ : Cfg) = some b at move
  unfold StackPhaseLink.image
  exact (Option.some.inj move).symm.trans (by
    change (⟨some (.output .queries),.output TilingOutputTM.clear,a.stk⟩ : Cfg) =
      ⟨some (.output .queries),.output TilingOutputTM.clear,StackPhaseLink.place outputPhase a.stk localTape⟩
    rw [preserve])

private theorem stay_output {a b : Cfg} (past : passedOutput a)
    (move : TilingCompilationTM.machine.step a = some b) : passedOutput b := by
  rcases past with ⟨tapes,q,rfl⟩ | ⟨stopped,_⟩
  · cases active : q.l with
    | none =>
      right
      unfold StackPhaseLink.image at move
      rw [active] at move
      have state : (⟨none,.output q.var,StackPhaseLink.place outputPhase tapes q.stk⟩ : Cfg) = b :=
        Option.some.inj move
      rw [← state]
      exact ⟨rfl,q.var,rfl⟩
    | some l =>
      let next := TM2.stepAux (TilingOutputTM.instructions l) q.var q.stk
      have localMove : TilingOutputTM.machine.step q = some next := by
        change TM2.step TilingOutputTM.instructions q = _
        rw [step_map, active]
        rfl
      have lift := StackPhaseLink.embed_step outputPhase output_injective (fun _ => rfl) tapes
        TilingOutputTM.instructions TilingCompilationTM.instructions (fun _ => rfl) localMove
      exact Or.inl ⟨tapes,next,(Option.some.inj move).symm.trans (Option.some.inj lift)⟩
  · change TM2.step TilingCompilationTM.instructions a = some b at move
    rw [step_map, stopped] at move
    cases move

private theorem before_output {c : Cfg} (prepared : c.l = some .enterOutput) : ¬ passedOutput c := by
  rintro (⟨tapes,q,rfl⟩ | ⟨stop,_⟩)
  · unfold StackPhaseLink.image at prepared
    cases active : q.l <;> rw [active] at prepared <;> cases prepared
  · rw [stop] at prepared
    cases prepared

private theorem before_agree (a : Cfg) (prepared : a.l ≠ some .enterOutput) :
    TilingCompilationTM.machine.step a = machine.step a := by
  obtain ⟨l,r,t⟩ := a
  cases l with
  | none => rfl
  | some l => cases l <;> first | rfl | exact False.elim (prepared rfl)

/-- The early-stopping compiler reaches the precise four-field entry point
within the certified clock of the original compiler. -/
theorem run_prepared (rate : Nat) (certified : TileClockCertificate rate)
    {raw : List Bool} {I : TilingInput} (decoded : readTilingInput raw = some I) :
    ∃ c : Cfg, Nonempty (EvalsToInTime machine.step (initList machine raw) (some c) (timeBoundAt rate raw.length)) ∧
      c.l = some .enterOutput ∧
      c.stk (.role .queries) = List.replicate (queryCount I.side.size I.tiles) () ∧
      c.stk (.sign .output) = TilingSignWord.planes (TilingSignWord.roles I.side.size I.tiles) ∧
      c.stk (.frame .output) = TilingFormulaEncoding.formula I.grid ∧
      c.stk (.seed (.raw (.arithmetic .threshold))) = ThresholdEncoding.encodeNat (2*(I.side*I.side)) := by
  obtain ⟨c,⟨run⟩,label,count,signs,formula,threshold⟩ := run_fields_at rate certified decoded
  have copied := keep_prefix TilingCompilationTM.machine.step machine.step (fun a => a.l = some .enterOutput)
    passedOutput before_agree leave_prepared stay_output run.steps (before_output label) run.evals_in_steps
  exact ⟨c,⟨⟨⟨run.steps,copied⟩,run.steps_le_m⟩⟩,label,count,signs,formula,threshold⟩

private theorem seed_injective : Function.Injective seedPhase.slot := by intro x y h; cases h; rfl

private theorem initial (raw : List Bool) :
    StackPhaseLink.image seedPhase (fun _ => []) (initList TilingSeedCompilerTM.machine raw) = initList machine raw := by
  have h := StackPhaseLink.place_agrees seedPhase seed_injective (fun _ => []) (initList machine raw).stk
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

private theorem reject_clock (n a b : Nat) :
    a*(n+1)^2+1 ≤ (a+b+100000)*(n+1)^8 := by ring_nf; omega

/-- The early-stopping compiler also rejects every malformed raw input in
its parser, without entering any of the output phases. -/
theorem run_invalid (raw : List Bool) (bad : readTilingInput raw = none) (rate : Nat) :
    ∃ c : Cfg, Nonempty (EvalsToInTime machine.step (initList machine raw) (some c) (timeBoundAt rate raw.length)) ∧
      c.l = none ∧ ∃ p : TilingInputTM.Register, c.var = .seed (.inl (.inl p)) := by
  have parsed : TilingInputTM.read raw = none := by
    rw [← TilingInputTM.read_refines] at bad
    cases status : TilingInputTM.read raw with
    | none => rfl
    | some f =>
      have okay := (parsed_fields_bounds status).1
      rw [status] at bad
      simp [TilingInputTM.Fields.toInput, okay] at bad
  obtain ⟨r,rrun,halted,p,reg⟩ := TilingSeedCompilerTM.run_invalid_seed raw parsed
  change TilingSeedCompilerTM.Cfg at r
  have stop : r.l = none := by
    obtain ⟨l,v,s⟩ := r
    cases l with | none => rfl | some l => cases halted
  let rejected : Cfg := ⟨none,.seed r.var,StackPhaseLink.place seedPhase (fun _ => []) r.stk⟩
  have endStep : TM2.step instructions (StackPhaseLink.image seedPhase (fun _ => []) r) = some rejected := by
    unfold StackPhaseLink.image rejected
    rw [stop,reg]
    rfl
  have run := StackPhaseLink.embed_run seedPhase seed_injective (fun _ => rfl) (fun _ => [])
    TilingSeedCompilerTM.instructions instructions (fun _ => rfl) rrun
  rw [initial] at run
  obtain ⟨run⟩ := run
  have finish : EvalsToInTime (TM2.step instructions) (StackPhaseLink.image seedPhase (fun _ => []) r)
      (some rejected) 1 := ⟨⟨1,endStep⟩,le_rfl⟩
  have all := EvalsToInTime.trans (TM2.step instructions) (TilingSeedCompilerTM.timeBound raw.length) 1 _ _ _
    run finish
  rw [Nat.add_comm] at all
  exact ⟨rejected,⟨⟨all.toEvalsTo,all.steps_le_m.trans
    (reject_clock raw.length seedCoefficient (TilingTileRowsTM.rowsClockCoefficient rate))⟩⟩,rfl,p,congrArg _ reg⟩

end

end NPOracle.GridTiling.TilingActualStart
