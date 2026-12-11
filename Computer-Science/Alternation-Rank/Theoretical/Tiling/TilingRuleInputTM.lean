import Theoretical.Tiling.TilingRuleInputTMModel
import Theoretical.Machines.Core.StackCopyTM
import Theoretical.Tiling.TilingParsedRules
import Theoretical.Tiling.TilingSideTM

namespace NPOracle.GridTiling.TilingRuleInputTM

open Turing StateTransition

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

private theorem parse_injective : Function.Injective parsePhase.slot := by intro x y h; cases h; rfl
private theorem copy_injective : Function.Injective copyPhase.slot := by
  intro x y h
  cases x <;> cases y <;> simp_all [copyPhase, copySlot, width]
private theorem split_injective : Function.Injective splitPhase.slot := by
  intro x y h
  cases x <;> cases y <;> simp_all [splitPhase, splitSlot, rules, width]
private theorem arithmetic_injective : Function.Injective arithmeticPhase.slot := by
  intro x y h
  cases x <;> cases y <;> simp_all [arithmeticPhase, arithmeticSlot, source]

private theorem initial (raw : List Bool) :
    StackPhaseLink.image parsePhase blank (initList TilingInputTM.machine raw) = initList machine raw := by
  have h := StackPhaseLink.place_agrees parsePhase parse_injective blank (initList machine raw).stk
    (initList TilingInputTM.machine raw).stk (fun k => by
      cases k with
      | header k => cases k <;> rfl
      | _ => rfl) (fun k missing => by
      cases k with
      | parse k => exact False.elim (missing ⟨k,rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem parsed_at (c : TilingInputTM.Cfg) (k : TilingInputTM.Stack) : parsedBank c (.parse k) = c.stk k :=
  StackPhaseLink.place_here parsePhase parse_injective blank c.stk k

private theorem parsed_other (c : TilingInputTM.Cfg) (k : Stack) (missing : ¬∃ i, Stack.parse i = k) :
    parsedBank c k = [] := StackPhaseLink.place_other parsePhase blank c.stk k missing

private theorem counted_other (f : TilingInputTM.Fields) (k : Stack) (missing : ¬∃ i, copyPhase.slot i = k) :
    countedBank f k = parsedBank (TilingInputTM.final f) k :=
  StackPhaseLink.place_other copyPhase _ _ k missing

private theorem split_other (f : TilingInputTM.Fields) (k : Stack) (missing : ¬∃ i, splitPhase.slot i = k) :
    splitBank f k = countedBank f k := StackPhaseLink.place_other splitPhase _ _ k missing

private theorem copy_in (f : TilingInputTM.Fields) :
    StackPhaseLink.place copyPhase (parsedBank (TilingInputTM.final f)) (StackCopyTM.start (countWord f) []).stk =
      parsedBank (TilingInputTM.final f) := by
  apply StackPhaseLink.place_agrees copyPhase copy_injective
  · intro k
    cases k with
    | source => exact parsed_at _ _
    | target => exact parsed_other _ _ (by simp [copyPhase, copySlot])
    | scratch => exact parsed_other _ _ (by simp [copyPhase, copySlot])
  · intro _ _
    rfl

private theorem split_in (f : TilingInputTM.Fields) :
    StackPhaseLink.place splitPhase (countedBank f)
      (RankHeaderTM.ready (.row false) { source := f.rules, width := countWord f, positiveRows := countWord f }).stk = countedBank f := by
  apply StackPhaseLink.place_agrees splitPhase split_injective
  · intro k
    cases k with
    | source =>
      change countedBank f rules = f.rules
      exact (counted_other f rules (by rintro ⟨k,h⟩; cases k <;> cases h)).trans (parsed_at _ _)
    | width =>
      change countedBank f width = countWord f
      exact StackPhaseLink.place_here copyPhase copy_injective _ _ .source
    | positiveRows =>
      change countedBank f .count = countWord f
      have h : countedBank f .count = countWord f ++ [] :=
        StackPhaseLink.place_here copyPhase copy_injective (parsedBank (TilingInputTM.final f))
          (StackCopyTM.final (countWord f) []).stk .target
      simpa only [List.append_nil] using h
    | _ =>
      refine (counted_other f _ ?_).trans (parsed_other _ _ ?_)
      · rintro ⟨k,h⟩; cases k <;> cases h
      · simp [splitPhase, splitSlot]
  · intro _ _
    rfl

private theorem side_in (f : TilingInputTM.Fields) :
    StackPhaseLink.place arithmeticPhase (splitBank f) (initList TilingSideTM.machine f.side).stk = splitBank f := by
  apply StackPhaseLink.place_agrees arithmeticPhase arithmetic_injective
  · intro k
    cases k with
    | raw =>
      change splitBank f source = f.side
      refine (split_other f source ?_).trans ((counted_other f source ?_).trans (parsed_at _ _))
      · rintro ⟨k,h⟩; cases k <;> cases h
      · rintro ⟨k,h⟩; cases k <;> cases h
    | _ =>
      refine (split_other f _ ?_).trans ((counted_other f _ ?_).trans (parsed_other _ _ ?_))
      · rintro ⟨k,h⟩; cases k <;> cases h
      · rintro ⟨k,h⟩; cases k <;> cases h
      · simp [arithmeticPhase, arithmeticSlot]
  · intro _ _
    rfl

private theorem compose_clock {n d s : Nat} (hd : d ≤ n) (hs : s ≤ n) :
    8*(n+1)+1+2*(d+1)+1+(d*(2*d+3)+d*d+3)+1+24*(s+1)^2+1 ≤ timeBound n := by
  calc
    _ ≤ 8*(n+1)+1+2*(n+1)+1+(n*(2*n+3)+n*n+3)+1+24*(n+1)^2+1 := by gcongr
    _ ≤ timeBound n := by unfold timeBound; ring_nf; omega

/-- Parse the raw tiling bit string, split its two rule tables, compute the
side arithmetic, and halt. All stages execute within a single finite machine. -/
theorem run_valid_input (raw : List Bool) (f : TilingInputTM.Fields) (parsed : TilingInputTM.read raw = some f) :
    Nonempty (EvalsToInTime machine.step (initList machine raw)
      (some ⟨none, arithmeticPhase.save TilingSideTM.clear, resultBank f⟩) (timeBound raw.length)) := by
  obtain ⟨c, run, _, _, shape⟩ := TilingInputTM.run_input raw
  rw [shape f parsed] at run
  have inputRun := StackPhaseLink.embed_run parsePhase parse_injective (fun _ => rfl) blank
    TilingInputTM.instructions instructions (fun _ => rfl) run
  rw [initial] at inputRun
  let startCopy := StackPhaseLink.image copyPhase (parsedBank (TilingInputTM.final f)) (StackCopyTM.start (countWord f) [])
  have enterCopy : step (StackPhaseLink.image parsePhase blank (TilingInputTM.final f)) = some startCopy := by
    unfold startCopy StackPhaseLink.image
    rw [copy_in]
    rfl
  have countRun := StackPhaseLink.embed_run copyPhase copy_injective (fun _ => rfl) (parsedBank (TilingInputTM.final f))
    StackCopyTM.instructions instructions (fun _ => rfl) (StackCopyTM.run_copy (countWord f) [])
  let startSplit := StackPhaseLink.image splitPhase (countedBank f)
    (RankHeaderTM.ready (.row false) { source := f.rules, width := countWord f, positiveRows := countWord f })
  have enterSplit : step (StackPhaseLink.image copyPhase (parsedBank (TilingInputTM.final f)) (StackCopyTM.final (countWord f) [])) =
      some startSplit := by
    unfold startSplit StackPhaseLink.image
    rw [split_in]
    rfl
  have splitRun := StackPhaseLink.embed_run splitPhase split_injective (fun _ => rfl) (countedBank f)
    RankHeaderTM.instructions instructions (fun _ => rfl) (run_split_parsed_rules parsed)
  let startSide := StackPhaseLink.image arithmeticPhase (splitBank f) (initList TilingSideTM.machine f.side)
  have enterSide : step (StackPhaseLink.image splitPhase (countedBank f) (RankHeaderTM.headerFinal (splitHeader f))) = some startSide := by
    unfold startSide StackPhaseLink.image
    rw [side_in]
    rfl
  have sideRun := StackPhaseLink.embed_run arithmeticPhase arithmetic_injective (fun _ => rfl) (splitBank f)
    TilingSideTM.instructions instructions (fun _ => rfl) (TilingSideTM.run_arithmetic f.side).1
  have stop : step (StackPhaseLink.image arithmeticPhase (splitBank f) (TilingSideTM.final f.side)) =
      some ⟨none, arithmeticPhase.save TilingSideTM.clear, resultBank f⟩ := rfl
  have all := thenRun (thenRun (thenRun (thenRun (thenRun (thenRun inputRun (one enterCopy)) countRun)
    (one enterSplit)) splitRun) (one enterSide)) sideRun
  obtain ⟨_, _, hd, hs⟩ := parsed_fields_bounds parsed
  refine widen (thenRun all (one stop)) ?_
  simpa only [TilingInputTM.timeBound, countWord, List.length_replicate, TilingSideTM.timeBound] using compose_clock hd hs

private theorem result_other (f : TilingInputTM.Fields) (k : Stack) (missing : ¬∃ i, arithmeticPhase.slot i = k) :
    resultBank f k = splitBank f k := StackPhaseLink.place_other arithmeticPhase _ _ k missing

theorem result_arithmetic (f : TilingInputTM.Fields) (k : TilingSideTM.Stack) :
    resultBank f (arithmeticSlot k) = StackPhaseLink.encodeTape arithmeticPhase k ((TilingSideTM.final f.side).stk k) :=
  StackPhaseLink.place_here arithmeticPhase arithmetic_injective (splitBank f) (TilingSideTM.final f.side).stk k

theorem result_horizontal (f : TilingInputTM.Fields) : resultBank f horizontal = f.rules.take (f.tiles*f.tiles) :=
  (result_other f horizontal (by rintro ⟨k,h⟩; cases k <;> cases h)).trans
    (StackPhaseLink.place_here splitPhase split_injective (countedBank f) (RankHeaderTM.headerFinal (splitHeader f)).stk .signs)

theorem result_vertical (f : TilingInputTM.Fields) : resultBank f vertical = f.rules.drop (f.tiles*f.tiles) :=
  (result_other f vertical (by rintro ⟨k,h⟩; cases k <;> cases h)).trans
    (StackPhaseLink.place_here splitPhase split_injective (countedBank f) (RankHeaderTM.headerFinal (splitHeader f)).stk .source)

theorem result_tile_count (f : TilingInputTM.Fields) : resultBank f width = countWord f :=
  (result_other f width (by rintro ⟨k,h⟩; cases k <;> cases h)).trans
    (StackPhaseLink.place_here splitPhase split_injective (countedBank f) (RankHeaderTM.headerFinal (splitHeader f)).stk .width)

theorem result_corner (f : TilingInputTM.Fields) : resultBank f (.parse .corner) = List.replicate f.corner () := by
  refine (result_other f _ ?_).trans ((split_other f _ ?_).trans ((counted_other f _ ?_).trans (parsed_at _ _)))
  · rintro ⟨k,h⟩; cases k <;> cases h
  · rintro ⟨k,h⟩; cases k <;> cases h
  · rintro ⟨k,h⟩; cases k <;> cases h

theorem invalid_halts_in_parse (raw : List Bool) (bad : TilingInputTM.read raw = none) :
    ∃ stop, Nonempty (EvalsToInTime machine.step (initList machine raw) (some stop) (timeBound raw.length)) ∧
      machine.step stop = none ∧ ∃ p : TilingInputTM.Register, stop.var = .inl p ∧ p.accepted = false := by
  obtain ⟨c, run, halted, result, _⟩ := TilingInputTM.run_input raw
  change TilingInputTM.Cfg at c
  have stop : c.l = none := by
    obtain ⟨l, r, t⟩ := c
    cases l with | none => rfl | some l => cases halted
  have no : c.var.accepted = false := by
    cases h : c.var.accepted <;> simp [TilingInputTM.result, h, bad] at result ⊢
  let reject : Cfg := ⟨none, parsePhase.save c.var, parsedBank c⟩
  have check : step (StackPhaseLink.image parsePhase blank c) = some reject := by
    unfold StackPhaseLink.image
    rw [stop]
    simp [step, instructions, parsePhase, reject, parsedBank, no, TM2.step, TM2.stepAux]
  have inputRun := StackPhaseLink.embed_run parsePhase parse_injective (fun _ => rfl) blank
    TilingInputTM.instructions instructions (fun _ => rfl) run
  rw [initial] at inputRun
  refine ⟨reject, widen (thenRun inputRun (one check)) ?_, rfl, c.var, rfl, no⟩
  simp only [TilingInputTM.timeBound, timeBound]
  ring_nf
  omega

/-- The same finite preprocessing machine halts in the rejecting parser
state for every malformed tiling bit string. -/
theorem run_invalid_input (raw : List Bool) (bad : TilingInputTM.read raw = none) :
    ∃ stop, Nonempty (EvalsToInTime machine.step (initList machine raw) (some stop) (timeBound raw.length)) ∧
      machine.step stop = none ∧ (parsePhase.load stop.var).accepted = false := by
  obtain ⟨stop, run, halt, p, hp, denied⟩ := invalid_halts_in_parse raw bad
  exact ⟨stop,run,halt,by rw [hp]; exact denied⟩

end NPOracle.GridTiling.TilingRuleInputTM
