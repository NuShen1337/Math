import Theoretical.Tiling.TilingSeedCompilerTMModel
import Theoretical.Tiling.TilingFieldPreparationTM
import Theoretical.Tiling.TilingTileCounterTM
import Theoretical.Tiling.TilingTileSeedLoaderTM
import Theoretical.Tiling.TilingTileRowsTMModel

namespace NPOracle.GridTiling.TilingSeedCompilerTM

open Turing StateTransition TilingTileSeedRecipe ThresholdEncoding

noncomputable section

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

private theorem raw_injective : Function.Injective rawPhase.slot := by intro x y h; cases h; rfl

private def prepDecode : Stack → Option TilingFieldPreparationTM.Stack
  | .raw (.arithmetic .side) => some .sideLittle
  | .raw (.arithmetic .width) => some .widthBits
  | .raw (.parse .corner) => some .cornerCount
  | .raw (.parse (.header .width)) => some (.basis .tiles)
  | .raw (.arithmetic .predecessor) => some (.word (.bound .previous))
  | .raw (.rule .signs) => some (.word (.rule false))
  | .raw (.parse (.header .signs)) => some (.word (.rule true))
  | .prepared k => some k
  | _ => none

private theorem prepDecode_slot (k : TilingFieldPreparationTM.Stack) : prepDecode (prepSlot k) = some k := by
  cases k with
  | word b => cases b with | rule v => cases v <;> rfl | bound k => cases k <;> rfl
  | basis k => cases k <;> rfl
  | _ => rfl

private theorem prep_injective : Function.Injective prepPhase.slot := by
  intro x y h
  change prepSlot x = prepSlot y at h
  have e := congrArg prepDecode h
  rw [prepDecode_slot, prepDecode_slot] at e
  exact Option.some.inj e

private def counterDecode : Stack → Option TilingTileCounterTM.Stack
  | .count k => some (.result k)
  | .countScratch => some .scratch
  | k => match prepDecode k with | some (.basis term) => some (.basis term) | _ => none

private theorem counterDecode_slot (k : TilingTileCounterTM.Stack) : counterDecode (counterSlot k) = some k := by
  cases k with
  | basis term => cases term <;> rfl
  | _ => rfl

private theorem counter_injective : Function.Injective counterPhase.slot := by
  intro x y h
  change counterSlot x = counterSlot y at h
  have e := congrArg counterDecode h
  rw [counterDecode_slot, counterDecode_slot] at e
  exact Option.some.inj e

private def loaderDecode : Stack → Option TilingTileSeedLoaderTM.Stack
  | .count k => some (.count k)
  | .seed k => some (.seed k)
  | k => match prepDecode k with
    | some (.word b) => some (.word b)
    | some .cornerFlag => some .corner
    | some .savedWord => some .savedWord
    | some .savedCount => some .savedCount
    | _ => none

private theorem loaderDecode_slot (k : TilingTileSeedLoaderTM.Stack) : loaderDecode (loaderSlot k) = some k := by
  cases k with
  | word b => cases b with | bound b => cases b <;> rfl | rule dir => cases dir <;> rfl
  | _ => rfl

private theorem loader_injective : Function.Injective loaderPhase.slot := by
  intro x y h
  change loaderSlot x = loaderSlot y at h
  have e := congrArg loaderDecode h
  rw [loaderDecode_slot, loaderDecode_slot] at e
  exact Option.some.inj e

private theorem initial (raw : List Bool) :
    StackPhaseLink.image rawPhase blank (initList TilingRuleInputTM.machine raw) = initList machine raw := by
  have h := StackPhaseLink.place_agrees rawPhase raw_injective blank (initList machine raw).stk
    (initList TilingRuleInputTM.machine raw).stk (fun k => by
      cases k with
      | parse k => cases k with | header k => cases k <;> rfl | _ => rfl
      | _ => rfl) (fun k missing => by
      cases k with
      | raw k => exact False.elim (missing ⟨k,rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem raw_at (f : TilingInputTM.Fields) (k : TilingRuleInputTM.Stack) :
    rawBank f (.raw k) = TilingRuleInputTM.resultBank f k := StackPhaseLink.place_here rawPhase raw_injective _ _ k

private theorem raw_other (f : TilingInputTM.Fields) (k : Stack) (missing : ¬∃ i, Stack.raw i = k) :
    rawBank f k = [] := StackPhaseLink.place_other rawPhase _ _ _ missing

private theorem prepped_at (f : TilingInputTM.Fields) (k : TilingFieldPreparationTM.Stack) :
    preppedBank f (prepSlot k) = StackPhaseLink.encodeTape prepPhase k ((TilingFieldPreparationTM.final f).stk k) :=
  StackPhaseLink.place_here prepPhase prep_injective _ _ k

private theorem prepped_other (f : TilingInputTM.Fields) (k : Stack) (missing : ¬∃ i, prepSlot i = k) :
    preppedBank f k = rawBank f k := StackPhaseLink.place_other prepPhase _ _ _ missing

private theorem counted_at (f : TilingInputTM.Fields) (k : TilingTileCounterTM.Stack) :
    countedBank f (counterSlot k) = StackPhaseLink.encodeTape counterPhase k ((TilingTileCounterTM.final (basisWords f)).stk k) :=
  StackPhaseLink.place_here counterPhase counter_injective _ _ k

private theorem counted_other (f : TilingInputTM.Fields) (k : Stack) (missing : ¬∃ i, counterSlot i = k) :
    countedBank f k = preppedBank f k := StackPhaseLink.place_other counterPhase _ _ _ missing

private theorem prep_input (f : TilingInputTM.Fields) :
    StackPhaseLink.place prepPhase (rawBank f) (TilingFieldPreparationTM.start f).stk = rawBank f := by
  apply StackPhaseLink.place_agrees prepPhase prep_injective
  · intro k
    cases k with
    | sideLittle => exact (raw_at f _).trans (TilingRuleInputTM.result_arithmetic f .side)
    | widthBits => exact (raw_at f _).trans (TilingRuleInputTM.result_arithmetic f .width)
    | cornerCount => exact (raw_at f _).trans (TilingRuleInputTM.result_corner f)
    | basis term =>
      cases term with
      | tiles => exact (raw_at f _).trans (TilingRuleInputTM.result_tile_count f)
      | _ => exact raw_other f _ (by simp [prepPhase, prepSlot])
    | word s =>
      cases s with
      | bound b =>
        cases b with
        | previous => exact (raw_at f _).trans (TilingRuleInputTM.result_arithmetic f .predecessor)
        | _ => exact raw_other f _ (by simp [prepPhase, prepSlot])
      | rule dir =>
        cases dir
        · exact (raw_at f _).trans (TilingRuleInputTM.result_horizontal f)
        · exact (raw_at f _).trans (TilingRuleInputTM.result_vertical f)
    | _ => exact raw_other f _ (by simp [prepPhase,prepSlot])
  · intro _ _
    rfl

private theorem counter_input (f : TilingInputTM.Fields) :
    StackPhaseLink.place counterPhase (preppedBank f) (TilingTileCounterTM.start (basisWords f)).stk = preppedBank f := by
  apply StackPhaseLink.place_agrees counterPhase counter_injective
  · intro k
    cases k with
    | basis term =>
      have h := prepped_at f (.basis term)
      cases term <;> exact h
    | _ =>
      refine (prepped_other f _ ?_).trans (raw_other f _ ?_)
      · rintro ⟨k,h⟩
        cases k with
        | word s => cases s with | bound b => cases b <;> cases h | rule dir => cases dir <;> cases h
        | basis term => cases term <;> cases h
        | _ => cases h
      · simp [counterPhase,counterSlot]
  · intro _ _
    rfl

private theorem counter_off_prep (f : TilingInputTM.Fields) (k : TilingFieldPreparationTM.Stack)
    (outside : ∀ b, TilingFieldPreparationTM.Stack.basis b ≠ k) : countedBank f (prepSlot k) = preppedBank f (prepSlot k) := by
  apply counted_other
  rintro ⟨i,h⟩
  cases i with
  | basis b => exact outside b (prep_injective h)
  | _ =>
    cases k with
    | word s => cases s with | bound b => cases b <;> cases h | rule dir => cases dir <;> cases h
    | basis b => exact False.elim (outside b rfl)
    | _ => cases h

private theorem loader_input (f : TilingInputTM.Fields) :
    StackPhaseLink.place loaderPhase (countedBank f) (TilingTileSeedLoaderTM.start (preparedFields f)).stk = countedBank f := by
  apply StackPhaseLink.place_agrees loaderPhase loader_injective
  · intro k
    cases k with
    | word s =>
      have h := (counter_off_prep f (.word s) (by simp)).trans (prepped_at f (.word s))
      cases s with | bound b => cases b <;> exact h | rule dir => cases dir <;> exact h
    | count s => exact counted_at f (.result s)
    | corner => exact (counter_off_prep f .cornerFlag (by simp)).trans (prepped_at f .cornerFlag)
    | savedWord => exact (counter_off_prep f .savedWord (by simp)).trans (prepped_at f .savedWord)
    | savedCount => exact (counter_off_prep f .savedCount (by simp)).trans (prepped_at f .savedCount)
    | seed k =>
      refine (counted_other f _ ?_).trans ((prepped_other f _ ?_).trans (raw_other f _ ?_))
      · rintro ⟨q,h⟩
        cases q with | basis b => cases b <;> cases h | _ => cases h
      · rintro ⟨q,h⟩
        cases q with
        | word s => cases s with | bound b => cases b <;> cases h | rule dir => cases dir <;> cases h
        | basis b => cases b <;> cases h
        | _ => cases h
      · simp [loaderPhase,loaderSlot]
  · intro _ _
    rfl

theorem canonical_eq_arithmetic (f : TilingInputTM.Fields) (k : TilingLegalTM.Bound) :
    canonicalWords f k = TilingLegalTM.arithmeticWords f.side k := by cases k <;> rfl

theorem canonical_width (f : TilingInputTM.Fields) (k : TilingLegalTM.Bound) :
    (canonicalWords f k).length = (readNat f.side).size := by
  rw [canonical_eq_arithmetic]
  exact TilingLegalTM.arithmeticWords_width _ _

private theorem basis_exact (f : TilingInputTM.Fields) (hc : f.corner < f.tiles) (term : CounterTerm) :
    basisWords f term = List.replicate (term.count (readNat f.side).size (TilingTileRowsTM.firstTile (decoded f hc).grid)) () := by
  cases term with
  | half h => cases h <;> rfl
  | _ => rfl

theorem fields_exact {raw : List Bool} {f : TilingInputTM.Fields} (parsed : TilingInputTM.read raw = some f)
    (hc : f.corner < f.tiles) :
    let I := decoded f hc
    preparedFields f = value I.grid (TilingTileRowsTM.firstTile I.grid) (canonicalWords f) := by
  obtain ⟨hc', _, pos, neg⟩ := parsed_rules_exact parsed
  have words : (preparedFields f).word = (value (decoded f hc).grid (TilingTileRowsTM.firstTile (decoded f hc).grid)
      (canonicalWords f)).word := by
    funext k
    cases k with
    | bound b => rfl
    | rule dir =>
      cases dir
      · exact pos.symm
      · exact neg.symm
  have counts : (preparedFields f).count = (value (decoded f hc).grid (TilingTileRowsTM.firstTile (decoded f hc).grid)
      (canonicalWords f)).count := by
    funext src
    change (counterTerms src).flatMap (basisWords f) = _
    rw [funext (basis_exact f hc)]
    exact counter_exact (decoded f hc).grid (TilingTileRowsTM.firstTile (decoded f hc).grid) (canonicalWords f) src
  have corner : (preparedFields f).corner = (value (decoded f hc).grid (TilingTileRowsTM.firstTile (decoded f hc).grid)
      (canonicalWords f)).corner := by
    change (f.corner == 0) = (0 == f.corner)
    by_cases h : f.corner = 0 <;> simp [h, Eq.comm]
  exact (congrArg₂ (fun a b => Fields.mk a b (preparedFields f).corner) words counts).trans
    (congrArg (fun c => Fields.mk _ _ c) corner)

theorem seed_at {raw : List Bool} {f : TilingInputTM.Fields} (parsed : TilingInputTM.read raw = some f)
    (hc : f.corner < f.tiles) (k : TilingTilePayloadTM.Stack) :
    let I := decoded f hc
    seedBank f (.seed k) = (TilingTilePayloadTM.start I.grid (TilingTileRowsTM.firstTile I.grid) (canonicalWords f)).stk k := by
  have h : seedBank f (.seed k) = (TilingTileSeedLoaderTM.final (preparedFields f)).stk (.seed k) :=
    StackPhaseLink.place_here loaderPhase loader_injective _ _ (.seed k)
  rw [fields_exact parsed hc] at h
  exact h.trans (TilingTileSeedLoaderTM.output_template _ _ _ k)

private theorem seed_other (f : TilingInputTM.Fields) (k : Stack) (missing : ¬∃ i, loaderSlot i = k) :
    seedBank f k = countedBank f k := StackPhaseLink.place_other loaderPhase _ _ _ missing

theorem seed_basis (f : TilingInputTM.Fields) (term : CounterTerm) :
    seedBank f (prepSlot (.basis term)) = StackPhaseLink.encodeTape prepPhase (.basis term) (basisWords f term) := by
  have kept : seedBank f (prepSlot (.basis term)) = countedBank f (prepSlot (.basis term)) := by
    apply seed_other
    rintro ⟨k,h⟩
    cases k with
    | word s => have e : TilingFieldPreparationTM.Stack.word s = .basis term := prep_injective h; cases e
    | corner => have e : TilingFieldPreparationTM.Stack.cornerFlag = .basis term := prep_injective h; cases e
    | savedWord => have e : TilingFieldPreparationTM.Stack.savedWord = .basis term := prep_injective h; cases e
    | savedCount => have e : TilingFieldPreparationTM.Stack.savedCount = .basis term := prep_injective h; cases e
    | _ => cases term <;> cases h
  rw [kept]
  have h := counted_at f (.basis term)
  cases term <;> exact h

theorem seed_corner (f : TilingInputTM.Fields) : seedBank f (.raw (.parse .corner)) = List.replicate f.corner () := by
  change seedBank f (prepSlot .cornerCount) = _
  have kept : seedBank f (prepSlot .cornerCount) = countedBank f (prepSlot .cornerCount) := by
    apply seed_other
    rintro ⟨k,h⟩
    cases k with
    | word s => have e : TilingFieldPreparationTM.Stack.word s = .cornerCount := prep_injective h; cases e
    | corner => have e : TilingFieldPreparationTM.Stack.cornerFlag = .cornerCount := prep_injective h; cases e
    | savedWord => have e : TilingFieldPreparationTM.Stack.savedWord = .cornerCount := prep_injective h; cases e
    | savedCount => have e : TilingFieldPreparationTM.Stack.savedCount = .cornerCount := prep_injective h; cases e
    | _ => cases h
  rw [kept, counter_off_prep f .cornerCount (by simp)]
  exact prepped_at f .cornerCount

private theorem prep_away_threshold (k : TilingFieldPreparationTM.Stack) :
    prepSlot k ≠ .raw (.arithmetic .threshold) := by
  cases k with
  | word s => cases s with | bound b => cases b <;> simp [prepSlot] | rule dir => cases dir <;> simp [prepSlot,TilingRuleInputTM.horizontal,TilingRuleInputTM.vertical,TilingRuleInputTM.rules]
  | basis b => cases b <;> simp [prepSlot,TilingRuleInputTM.width]
  | _ => simp [prepSlot]

theorem seed_threshold (f : TilingInputTM.Fields) : seedBank f (.raw (.arithmetic .threshold)) =
    encodeNat (2*(readNat f.side * readNat f.side)) := by
  let k : Stack := .raw (.arithmetic .threshold)
  refine (seed_other f k ?_).trans ((counted_other f k ?_).trans ((prepped_other f k ?_).trans ((raw_at f _).trans ?_)))
  · rintro ⟨a,e⟩
    change loaderSlot a = .raw (.arithmetic .threshold) at e
    cases a with
    | word s => exact prep_away_threshold (.word s) e
    | corner => exact prep_away_threshold .cornerFlag e
    | savedWord => exact prep_away_threshold .savedWord e
    | savedCount => exact prep_away_threshold .savedCount e
    | _ => cases e
  · rintro ⟨a,e⟩
    change counterSlot a = .raw (.arithmetic .threshold) at e
    cases a with
    | basis b => exact prep_away_threshold (.basis b) e
    | _ => cases e
  · rintro ⟨a,e⟩
    exact prep_away_threshold a e
  · exact TilingRuleInputTM.result_arithmetic f .threshold

private theorem clock_arithmetic (n w d ops bank : Nat) (hw : w ≤ n) (hd : d ≤ n) :
    64*(n+1)^2+1+TilingFieldPreparationTM.clock w d+1+(ops*(2*((n+1)^2+1))+1)+1+
      (bank*(2*(queryCount w d+1))+1)+1 ≤ (100+4*ops+52*bank)*(n+1)^2 := by
  unfold TilingFieldPreparationTM.clock
  rw [query_count]
  calc
    _ ≤ 64*(n+1)^2+1+(2*n+2*n*n+2*n+8)+1+(ops*(2*((n+1)^2+1))+1)+1+
        (bank*(2*(10*n+6+n+4*n^2+1))+1)+1 := by gcongr
    _ ≤ _ := by ring_nf; omega

/-- Run the finite input-to-template compiler on the original bit string.
The terminal template is the exact initial tape family of the first tile. -/
theorem run_seed_compiler (raw : List Bool) (f : TilingInputTM.Fields) (parsed : TilingInputTM.read raw = some f) :
    Nonempty (EvalsToInTime machine.step (initList machine raw) (some (final f)) (timeBound raw.length)) := by
  obtain ⟨hc, _, hd, hside⟩ := parsed_fields_bounds parsed
  let w := (readNat f.side).size
  let I := decoded f hc
  let tile := TilingTileRowsTM.firstTile I.grid
  let bound := (raw.length+1)^2
  have widthLength := BinaryWord.trim_length f.side
  rw [BinaryWord.trim_eq_encode, encodeNat_length] at widthLength
  have hw : w ≤ raw.length := widthLength.trans hside
  have countFits (term : CounterTerm) : (basisWords f term).length ≤ bound := by
    rw [basis_exact f hc, List.length_replicate]
    have wn : w ≤ bound := hw.trans (by dsimp [bound]; ring_nf; omega)
    have dn : f.tiles ≤ bound := hd.trans (by dsimp [bound]; ring_nf; omega)
    have square : f.tiles*f.tiles ≤ bound := (Nat.mul_le_mul hd hd).trans (by dsimp [bound]; ring_nf; omega)
    cases term with
    | one => change 1 ≤ (raw.length+1)^2; ring_nf; omega
    | width => exact wn
    | tiles => exact dn
    | square => exact square
    | half h => cases h with
      | before => exact Nat.zero_le _
      | after => exact (Nat.sub_le _ _).trans dn
  have rawRun := StackPhaseLink.embed_run rawPhase raw_injective (fun _ => rfl) blank
    TilingRuleInputTM.instructions instructions (fun _ => rfl) (TilingRuleInputTM.run_valid_input raw f parsed)
  rw [initial] at rawRun
  let rawEnd : TilingRuleInputTM.Cfg := ⟨none,TilingRuleInputTM.arithmeticPhase.save TilingSideTM.clear,TilingRuleInputTM.resultBank f⟩
  have enterPrep : step (StackPhaseLink.image rawPhase blank rawEnd) =
      some (StackPhaseLink.image prepPhase (rawBank f) (TilingFieldPreparationTM.start f)) := by
    unfold StackPhaseLink.image
    rw [prep_input]
    rfl
  have prepRun := StackPhaseLink.embed_run prepPhase prep_injective (fun _ => rfl) (rawBank f)
    TilingFieldPreparationTM.instructions instructions (fun _ => rfl) (TilingFieldPreparationTM.run_prepare_fields parsed)
  have enterCounter : step (StackPhaseLink.image prepPhase (rawBank f) (TilingFieldPreparationTM.final f)) =
      some (StackPhaseLink.image counterPhase (preppedBank f) (TilingTileCounterTM.start (basisWords f))) := by
    unfold StackPhaseLink.image
    rw [counter_input]
    rfl
  have counterRun := StackPhaseLink.embed_run counterPhase counter_injective (fun _ => rfl) (preppedBank f)
    TilingTileCounterTM.instructions instructions (fun _ => rfl) (TilingTileCounterTM.run_counters (basisWords f) bound countFits)
  have enterLoader : step (StackPhaseLink.image counterPhase (preppedBank f) (TilingTileCounterTM.final (basisWords f))) =
      some (StackPhaseLink.image loaderPhase (countedBank f) (TilingTileSeedLoaderTM.start (preparedFields f))) := by
    unfold StackPhaseLink.image
    rw [loader_input]
    rfl
  have loaderRun := (TilingTileSeedLoaderTM.run_exact_template I.grid tile (canonicalWords f) (canonical_width f)).1
  rw [← fields_exact parsed hc] at loaderRun
  have loadRun := StackPhaseLink.embed_run loaderPhase loader_injective (fun _ => rfl) (countedBank f)
    TilingTileSeedLoaderTM.instructions instructions (fun _ => rfl) loaderRun
  have stop : step (StackPhaseLink.image loaderPhase (countedBank f) (TilingTileSeedLoaderTM.final (preparedFields f))) = some (final f) := rfl
  have run := thenRun (thenRun (thenRun (thenRun (thenRun (thenRun (thenRun rawRun (one enterPrep)) prepRun)
    (one enterCounter)) counterRun) (one enterLoader)) loadRun) (one stop)
  refine widen run ?_
  exact clock_arithmetic raw.length w f.tiles _ _ hw hd

private theorem invalid_clock (n a b : Nat) : 64*(n+1)^2+1 ≤ (100+4*a+52*b)*(n+1)^2 := by
  ring_nf
  omega

theorem run_invalid_seed (raw : List Bool) (bad : TilingInputTM.read raw = none) :
    ∃ stop, Nonempty (EvalsToInTime machine.step (initList machine raw) (some stop) (timeBound raw.length)) ∧
      machine.step stop = none ∧ ∃ p : TilingInputTM.Register, stop.var = .inl (.inl p) := by
  obtain ⟨r, run, halted, p, reg, _⟩ := TilingRuleInputTM.invalid_halts_in_parse raw bad
  change TilingRuleInputTM.Cfg at r
  have stop : r.l = none := by
    obtain ⟨l, v, t⟩ := r
    cases l with | none => rfl | some l => cases halted
  let rejected : Cfg := ⟨none, .inl (.inl p), StackPhaseLink.place rawPhase blank r.stk⟩
  have exit : step (StackPhaseLink.image rawPhase blank r) = some rejected := by
    unfold StackPhaseLink.image
    rw [stop, reg]
    rfl
  have inputRun := StackPhaseLink.embed_run rawPhase raw_injective (fun _ => rfl) blank
    TilingRuleInputTM.instructions instructions (fun _ => rfl) run
  rw [initial] at inputRun
  exact ⟨rejected, widen (thenRun inputRun (one exit)) (invalid_clock _ _ _), rfl, p, rfl⟩

end

end NPOracle.GridTiling.TilingSeedCompilerTM
