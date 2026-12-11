import Theoretical.Rank.GlobalRankSearchTMModel
import Theoretical.Rank.GlobalRankSearchValue
import Theoretical.Machines.Core.TimedMachine

namespace NPOracle.GlobalRankSearchTM

open Turing StateTransition StackPhaseLink

private abbrev Tapes := ∀ k, List (Alphabet k)
private def blank : Tapes := fun _ => []

private theorem expand_injective : Function.Injective expandPhase.slot := fun _ _ h => Stack.expand.inj h

private theorem search_injective : Function.Injective searchPhase.slot := by
  intro a b h
  cases a <;> cases b <;> simp_all [searchPhase, searchSlot]

private theorem expand_start (input : List Bool) :
    image expandPhase blank (initList GlobalRankExpandTM.machine input) = initList machine input := by
  have hstacks : place expandPhase blank (initList GlobalRankExpandTM.machine input).stk =
      (initList machine input).stk := by
    apply place_agrees expandPhase expand_injective
    · intro k
      cases k with
      | header k => cases k <;> rfl
      | _ => rfl
    · intro k h
      cases k with
      | expand k => exact (h ⟨k, rfl⟩).elim
      | search k => cases k <;> rfl
  unfold image
  rw [hstacks]
  rfl

private theorem expand_step (answer : List Bool → Bool) (a b : GlobalRankExpandTM.Cfg)
    (h : GlobalRankExpandTM.machine.step a = some b) :
    step answer (image expandPhase blank a) = some (image expandPhase blank b) := by
  have hh := embed_step expandPhase expand_injective (fun _ => rfl) blank
    GlobalRankExpandTM.instructions instructions (fun _ => rfl) h
  cases a with
  | mk l r t =>
    cases l with
    | none => cases h
    | some l => exact hh

private theorem search_step (answer : List Bool → Bool) (frame : Tapes) (a b : RankSearchTM.Cfg)
    (h : RankSearchTM.step answer a = some b) :
    step answer (image searchPhase frame a) = some (image searchPhase frame b) := by
  cases a with
  | mk label r t =>
    cases label with
    | none => cases h
    | some l =>
      by_cases hAsk : l = .search .ask
      · subst l
        simp only [RankSearchTM.step] at h
        cases h
        let k : RankSearchTM.Stack := .search (.source .selected)
        let q : RankSearchTM.Stack := .search .query
        let bank := place searchPhase frame t
        let next := answer (t q) :: t k
        have query : bank (searchPhase.slot q) = t q := place_here searchPhase search_injective frame t q
        have selected : bank (searchPhase.slot k) = t k := place_here searchPhase search_injective frame t k
        change some (⟨some (.search (.search .drain)), .search (.bit none),
          Function.update bank (searchPhase.slot k) (answer (bank (searchPhase.slot q)) :: bank (searchPhase.slot k))⟩ : Cfg) =
          some (⟨some (.search (.search .drain)), .search (.bit none),
            place searchPhase frame (Function.update t k next)⟩ : Cfg)
        rw [query, selected]
        exact congrArg (fun tape : Tapes => some
          (⟨some (.search (.search .drain)), .search (.bit none), tape⟩ : Cfg))
          (place_update searchPhase search_injective frame t k next)
      · have ordinary : RankSearchTM.machine.step ⟨some l, r, t⟩ = some b := by
          cases l with
          | search l => cases l <;> first | exact h | cases (hAsk rfl)
          | _ => exact h
        have mapped := embed_step searchPhase search_injective (fun _ => rfl) frame
          RankSearchTM.instructions instructions (fun _ => rfl) ordinary
        cases l with
        | search l => cases l <;> first | exact mapped | cases (hAsk rfl)
        | _ => exact mapped

private theorem expand_halt_label {e : GlobalRankExpandTM.Cfg} (halt : GlobalRankExpandTM.machine.step e = none) :
    e.l = none := by
  cases e with
  | mk l r t => cases l with
    | none => rfl
    | some l => cases halt

private theorem search_halt_label (answer : List Bool → Bool) {a : RankSearchTM.Cfg}
    (halt : RankSearchTM.step answer a = none) : a.l = none := by
  cases a with
  | mk l r t =>
    cases l with
    | none => rfl
    | some l =>
      cases l with
      | search l => cases l <;> cases halt
      | _ => cases halt

private theorem shared_input (e : GlobalRankExpandTM.Cfg) (ha : e.var.accepted = true) :
    place searchPhase (place expandPhase blank e.stk)
      (initList RankSearchTM.machine (GlobalRankExpandTM.result e)).stk =
      place expandPhase blank e.stk := by
  have hread : GlobalRankExpandTM.result e = e.stk (.header .source) := by
    simp [GlobalRankExpandTM.result, ha]
  apply place_agrees searchPhase search_injective
  · intro k
    cases k with
    | input =>
      exact (place_here expandPhase expand_injective blank e.stk (.header .source)).trans hread.symm
    | scratch =>
      exact place_other expandPhase blank e.stk (.search .scratch) (fun ⟨_, hx⟩ => by cases hx)
    | compiler k =>
      exact place_other expandPhase blank e.stk (.search (.compiler k)) (fun ⟨_, hx⟩ => by cases hx)
    | search k =>
      exact place_other expandPhase blank e.stk (.search (.search k)) (fun ⟨_, hx⟩ => by cases hx)
  · intro _ _
    rfl

private theorem handoff (answer : List Bool → Bool) (e : GlobalRankExpandTM.Cfg)
    (hl : e.l = none) (ha : e.var.accepted = true) :
    step answer (image expandPhase blank e) =
      some (image searchPhase (place expandPhase blank e.stk)
        (initList RankSearchTM.machine (GlobalRankExpandTM.result e))) := by
  unfold image
  rw [hl, shared_input e ha]
  change some (TM2.stepAux (instructions .afterExpand) (.expand e.var) (place expandPhase blank e.stk)) = _
  simp only [instructions, TM2.stepAux, expandRegister, ha, Bool.cond_true]
  rfl

private def finish (r : Register) (t : Tapes) : Cfg := ⟨none, r, t⟩

private theorem finish_search (answer : List Bool → Bool) (frame : Tapes) {a : RankSearchTM.Cfg}
    (hl : a.l = none) :
    step answer (image searchPhase frame a) = some (finish (.search a.var) (place searchPhase frame a.stk)) := by
  unfold image
  rw [hl]
  rfl

private theorem finish_rejected (answer : List Bool → Bool) {e : GlobalRankExpandTM.Cfg}
    (hl : e.l = none) (ha : e.var.accepted = false) :
    step answer (image expandPhase blank e) = some (finish (.expand e.var) (place expandPhase blank e.stk)) := by
  unfold image
  rw [hl]
  change some (TM2.stepAux (instructions .afterExpand) (.expand e.var) (place expandPhase blank e.stk)) = _
  simp only [instructions, TM2.stepAux, expandRegister, ha, Bool.cond_false, finish]

private abbrev RunsIn (answer : List Bool → Bool) (a b : Cfg) (steps : Nat) : Prop :=
  Nonempty (EvalsToInTime (step answer) a (some b) steps)

private theorem one {answer : List Bool → Bool} {a b : Cfg} (h : step answer a = some b) : RunsIn answer a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {answer : List Bool → Bool} {a b c : Cfg} {m n : Nat}
    (h : RunsIn answer a b m) (k : RunsIn answer b c n) : RunsIn answer a c (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (step answer) m n a b (some c) h k⟩

private theorem widen {answer : List Bool → Bool} {a b : Cfg} {m n : Nat}
    (h : RunsIn answer a b m) (le : m ≤ n) : RunsIn answer a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans le⟩⟩

/-- Exact global rank in one finite oracle machine. The expanded word is
passed directly to the search program on the same physical stack. -/
theorem exactValueMachine (input : List Bool) :
    let answer (word : List Bool) := @decide (ActualRankEncoding.Language word) (Classical.propDecidable _)
    ∃ c, Nonempty (EvalsToInTime (step answer) (initList machine input) (some c) (timeBound input.length)) ∧
      step answer c = none ∧
      (c.stk (.search (.search .output))).length =
        ((GlobalRankEncoding.readInstance input).map GlobalRankEncoding.Instance.queries).getD 0 ∧
      match GlobalRankEncoding.readInstance input with
      | none => ThresholdEncoding.readNat (c.stk (.search (.search .output))) = 0
      | some I =>
        IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries)
          (ThresholdEncoding.readNat (c.stk (.search (.search .output)))) := by
  dsimp only
  let answer (word : List Bool) := @decide (ActualRankEncoding.Language word) (Classical.propDecidable _)
  obtain ⟨e, a, he, heStop, hout, ha, haStop, hwidth, hvalue⟩ := GlobalRankEncoding.exactValueByExpansion input
  let frame := place expandPhase blank e.stk
  have hstage := map_timed_run (image expandPhase blank) (expand_step answer) he
  rw [expand_start] at hstage
  have hl := expand_halt_label heStop
  cases hs : e.var.accepted with
  | false =>
    let final := finish (.expand e.var) frame
    have houtEmpty : GlobalRankEncoding.expand input = [] :=
      hout.symm.trans (by simp [GlobalRankExpandTM.result, hs])
    have hparse : GlobalRankEncoding.readInstance input = none := by
      have hmap := GlobalRankEncoding.expand_read input
      rw [houtEmpty] at hmap
      change none = _ at hmap
      cases h : GlobalRankEncoding.readInstance input with
      | none => rfl
      | some I => simp [h] at hmap
    have houtput : final.stk (.search (.search .output)) = [] :=
      place_other expandPhase blank e.stk _ (fun ⟨_, h⟩ => by cases h)
    refine ⟨final, widen (thenRun hstage (one (finish_rejected answer hl hs))) ?_, rfl, ?_, ?_⟩
    · unfold timeBound
      omega
    · rw [houtput, hparse]
      rfl
    · rw [houtput, hparse]
      rfl
  | true =>
    let final := finish (.search a.var) (place searchPhase frame a.stk)
    have hrun := map_timed_run (image searchPhase frame) (search_step answer frame) ha
    have hentry := one (handoff answer e hl hs)
    have hall := thenRun (thenRun hstage hentry)
      (thenRun hrun (one (finish_search answer frame (search_halt_label answer haStop))))
    have houtput : final.stk (.search (.search .output)) = a.stk (.search .output) :=
      place_here searchPhase search_injective frame a.stk (.search .output)
    refine ⟨final, widen hall ?_, rfl, ?_, ?_⟩
    · unfold timeBound
      omega
    · simpa only [houtput] using hwidth
    · cases h : GlobalRankEncoding.readInstance input <;> simpa only [houtput, h] using hvalue

end NPOracle.GlobalRankSearchTM
