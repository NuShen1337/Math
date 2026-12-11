import Theoretical.Rank.RankSearchTMModel
import Theoretical.Rank.RankInstanceTM
import Theoretical.Rank.RankBisectionTM
import Theoretical.Machines.Core.TimedMachine

namespace NPOracle.RankSearchTM

open Turing StateTransition

private abbrev CompilerTapes := ∀ k, List (RankInstanceTM.Alphabet k)
private abbrev SearchTapes := ∀ k, List (RankBisectionTM.Alphabet k)
private abbrev Tapes := ∀ k, List (Alphabet k)

private def tapes (compiler : CompilerTapes) (search : SearchTapes)
    (input scratch : List Bool := []) : Tapes
  | .input => input
  | .scratch => scratch
  | .compiler k => compiler k
  | .search k => search k

private def compilerImage (search : SearchTapes) (c : RankInstanceTM.Cfg) : Cfg :=
  ⟨some (c.l.elim .afterCompiler .compiler), .compiler c.var, tapes c.stk search⟩

private def searchImage (compiler : CompilerTapes) (c : RankBisectionTM.Cfg) : Cfg :=
  ⟨c.l.map .search, .bit c.var, tapes compiler c.stk⟩

private theorem updateCompiler (compiler : CompilerTapes) (search : SearchTapes)
    (k : RankInstanceTM.Stack) (w : List (RankInstanceTM.Alphabet k))
    (input scratch : List Bool) :
    Function.update (tapes compiler search input scratch) (.compiler k) w =
      tapes (Function.update compiler k w) search input scratch := by
  funext j
  cases j with
  | compiler j =>
    by_cases h : j = k
    · subst j
      simp [tapes]
    · simp [tapes, h]
  | _ => simp [tapes, Function.update_of_ne]

private theorem updateSearch (compiler : CompilerTapes) (search : SearchTapes)
    (k : RankBisectionTM.Stack) (w : List (RankBisectionTM.Alphabet k))
    (input scratch : List Bool) :
    Function.update (tapes compiler search input scratch) (.search k) w =
      tapes compiler (Function.update search k w) input scratch := by
  funext j
  cases j with
  | search j =>
    by_cases h : j = k
    · subst j
      simp [tapes]
    · simp [tapes, h]
  | _ => simp [tapes, Function.update_of_ne]

private theorem lift_compiler_aux (search : SearchTapes) (q : RankInstanceTM.Code)
    (r : RankInstanceTM.Register) (t : CompilerTapes) :
    TM2.stepAux (liftCompiler q) (.compiler r) (tapes t search) =
      compilerImage search (TM2.stepAux q r t) := by
  induction q generalizing r t with
  | push k f q ih =>
    simp only [liftCompiler, TM2.stepAux, compilerState, tapes, updateCompiler]
    exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [liftCompiler, TM2.stepAux, compilerState, tapes, updateCompiler]
    exact ih _ _
  | load f q ih => exact ih _ _
  | branch f a b ha hb => cases h : f r <;> simp [liftCompiler, TM2.stepAux, compilerState, h, ha, hb]
  | goto f => rfl
  | halt => rfl

private theorem lift_compiler_step (answer : List Bool → Bool) (search : SearchTapes)
    (a b : RankInstanceTM.Cfg) (h : RankInstanceTM.machine.step a = some b) :
    step answer (compilerImage search a) = some (compilerImage search b) := by
  cases a with
  | mk l r t =>
    cases l with
    | none => cases h
    | some l =>
      change some (TM2.stepAux (RankInstanceTM.instructions l) r t) = some b at h
      cases h
      change some (TM2.stepAux (liftCompiler (RankInstanceTM.instructions l)) (.compiler r) (tapes t search)) = _
      exact congrArg some (lift_compiler_aux search (RankInstanceTM.instructions l) r t)

private theorem lift_search_aux (compiler : CompilerTapes) (q : RankBisectionTM.Code)
    (r : Option Bool) (t : SearchTapes) :
    TM2.stepAux (liftSearch q) (.bit r) (tapes compiler t) =
      searchImage compiler (TM2.stepAux q r t) := by
  induction q generalizing r t with
  | push k f q ih =>
    simp only [liftSearch, TM2.stepAux, bitState, tapes, updateSearch]
    exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [liftSearch, TM2.stepAux, bitState, tapes, updateSearch]
    exact ih _ _
  | load f q ih => exact ih _ _
  | branch f a b ha hb => cases h : f r <;> simp [liftSearch, TM2.stepAux, bitState, h, ha, hb]
  | goto f => rfl
  | halt => rfl

private theorem lift_search_step (answer : List Bool → Bool) (compiler : CompilerTapes)
    (a b : RankBisectionTM.Cfg) (h : RankBisectionTM.step answer a = some b) :
    step answer (searchImage compiler a) = some (searchImage compiler b) := by
  cases a with
  | mk l r t =>
    cases l with
    | none => cases h
    | some l =>
      by_cases oracle : l = .ask
      · subst l
        simp only [RankBisectionTM.step] at h
        cases h
        simp only [searchImage, Option.map_some, step, tapes, updateSearch]
      · have hs : RankBisectionTM.step answer ⟨some l, r, t⟩ =
            some (TM2.stepAux (RankBisectionTM.instructions l) r t) := by
          cases l <;> first | rfl | cases (oracle rfl)
        rw [hs] at h
        cases h
        have hg : step answer (searchImage compiler ⟨some l, r, t⟩) =
            some (TM2.stepAux (liftSearch (RankBisectionTM.instructions l)) (.bit r) (tapes compiler t)) := by
          cases l <;> first | rfl | cases (oracle rfl)
        rw [hg, lift_search_aux]

private theorem search_halts (answer : List Bool → Bool) (compiler : CompilerTapes)
    {c : RankBisectionTM.Cfg} (h : RankBisectionTM.step answer c = none) :
    step answer (searchImage compiler c) = none := by
  cases c with
  | mk l r t =>
    cases l with
    | none => rfl
    | some l => cases l <;> cases h

private abbrev RunsIn (answer : List Bool → Bool) (a b : Cfg) (time : Nat) : Prop :=
  Nonempty (EvalsToInTime (step answer) a (some b) time)

private theorem one {answer : List Bool → Bool} {a b : Cfg} (h : step answer a = some b) : RunsIn answer a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {answer : List Bool → Bool} {a b c : Cfg} {p q : Nat}
    (h : RunsIn answer a b p) (k : RunsIn answer b c q) : RunsIn answer a c (p + q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (step answer) p q a b (some c) h k⟩

private theorem widen {answer : List Bool → Bool} {a b : Cfg} {p q : Nat}
    (h : RunsIn answer a b p) (hp : p ≤ q) : RunsIn answer a b q := by
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans hp⟩⟩

private def sourceTapes (bits : List Bool) : CompilerTapes
  | .compiler .source => bits
  | _ => []

private theorem compiler_init_stacks (bits : List Bool) :
    (initList RankInstanceTM.machine bits).stk = sourceTapes bits := by
  funext k
  cases k with
  | compiler k => cases k <;> rfl
  | _ => rfl

private def bisectionTapes (reversed pending : List Bool) : SearchTapes
  | .source .header => reversed
  | .source .pending => pending
  | _ => []

private def copying (input reversed : List Bool) : Cfg :=
  ⟨some .copyInput, .bit none, tapes (sourceTapes []) (bisectionTapes reversed []) input reversed⟩

private def restoring (header reversed stored : List Bool) : Cfg :=
  ⟨some .restoreInput, .bit none, tapes (sourceTapes stored) (bisectionTapes header []) [] reversed⟩

local macro "prepare_step" : tactic =>
  `(tactic| simp [step, machine, TM2.step, TM2.stepAux, instructions, bitState, compilerState, jump, tapes]
    <;> congr <;> funext k <;> cases k with
    | compiler k => cases k with
      | compiler k => cases k <;> simp [tapes, sourceTapes, initList, Function.update]
      | _ => simp [tapes, sourceTapes, initList, Function.update]
    | search k => cases k with
      | source f => cases f <;> simp [tapes, bisectionTapes, Function.update]
      | _ => simp [tapes, bisectionTapes, Function.update]
    | _ => rfl)

private theorem copy_step (answer : List Bool → Bool) (b : Bool) (rest rev : List Bool) :
    step answer (copying (b :: rest) rev) = some (copying rest (b :: rev)) := by
  unfold copying
  prepare_step

private theorem copy_end (answer : List Bool → Bool) (rev : List Bool) :
    step answer (copying [] rev) = some (restoring rev rev []) := by
  unfold copying restoring
  prepare_step

private theorem run_copy (answer : List Bool → Bool) (bits rev : List Bool) :
    RunsIn answer (copying bits rev)
      (restoring (bits.reverse ++ rev) (bits.reverse ++ rev) []) (bits.length + 1) := by
  induction bits generalizing rev with
  | nil => exact one (copy_end answer rev)
  | cons b bits ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_left_comm 1 bits.length, Nat.add_assoc] using
      thenRun (one (copy_step answer b bits rev)) (ih (b :: rev))

private theorem restore_step (answer : List Bool → Bool) (b : Bool) (header rest stored : List Bool) :
    step answer (restoring header (b :: rest) stored) = some (restoring header rest (b :: stored)) := by
  unfold restoring
  prepare_step

private theorem restore_end (answer : List Bool → Bool) (header stored : List Bool) :
    step answer (restoring header [] stored) =
      some (compilerImage (bisectionTapes header []) (initList RankInstanceTM.machine stored)) := by
  change step answer (restoring header [] stored) =
    some ⟨some (.compiler (.header .queries)), .compiler RankInstanceTM.clear,
      tapes (initList RankInstanceTM.machine stored).stk (bisectionTapes header [])⟩
  rw [compiler_init_stacks]
  unfold restoring
  prepare_step

private theorem run_restore (answer : List Bool → Bool) (header rev stored : List Bool) :
    RunsIn answer (restoring header rev stored)
      (compilerImage (bisectionTapes header []) (initList RankInstanceTM.machine (rev.reverse ++ stored)))
      (rev.length + 1) := by
  induction rev generalizing stored with
  | nil => exact one (restore_end answer header stored)
  | cons b rev ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_left_comm 1 rev.length, Nat.add_assoc] using
      thenRun (one (restore_step answer b header rev stored)) (ih (b :: stored))

private theorem run_load (answer : List Bool → Bool) (input : List Bool) :
    RunsIn answer (initList machine input)
      (compilerImage (bisectionTapes input.reverse []) (initList RankInstanceTM.machine input))
      (2 * (input.length + 1)) := by
  have hcopy := run_copy answer input []
  simp only [List.append_nil] at hcopy
  have h := thenRun hcopy (run_restore answer input.reverse input.reverse [])
  rw [List.append_nil, List.length_reverse, List.reverse_reverse, ← two_mul] at h
  have hstart : initList machine input = copying input [] := by
    unfold initList copying
    congr 1
    funext k
    cases k with
    | compiler k => cases k with
      | compiler k => cases k <;> rfl
      | _ => rfl
    | search k => cases k with
      | source f => cases f <;> rfl
      | _ => rfl
    | _ => rfl
  simpa only [hstart] using h

private def stagedCompiler (base : CompilerTapes) (suffix : List Bool) (width : List Unit) : CompilerTapes :=
  Function.update (Function.update base .arity width) (.compiler .source) suffix

private def preparing (l : Label) (base : CompilerTapes) (suffix : List Bool)
    (width : List Unit) (header pending : List Bool) : Cfg :=
  ⟨some l, .bit none, tapes (stagedCompiler base suffix width) (bisectionTapes header pending)⟩

private theorem read_suffix (base : CompilerTapes) (suffix : List Bool) (width : List Unit) :
    stagedCompiler base suffix width (.compiler .source) = suffix :=
  Function.update_self _ _ _

private theorem source_ne_width : RankInstanceTM.Stack.compiler .source ≠ .arity :=
  fun h => RankInstanceTM.Stack.noConfusion h

private theorem read_width (base : CompilerTapes) (suffix : List Bool) (width : List Unit) :
    stagedCompiler base suffix width .arity = width :=
  (Function.update_of_ne (Ne.symm source_ne_width) suffix (Function.update base .arity width)).trans
    (Function.update_self _ _ _)

private theorem set_suffix (base : CompilerTapes) (suffix after : List Bool) (width : List Unit) :
    Function.update (stagedCompiler base suffix width) (.compiler .source) after =
      stagedCompiler base after width :=
  Function.update_idem (β := fun k => List (RankInstanceTM.Alphabet k)) (a := .compiler .source) suffix after
    (Function.update base .arity width)

private theorem set_width (base : CompilerTapes) (suffix : List Bool) (width after : List Unit) :
    Function.update (stagedCompiler base suffix width) .arity after =
      stagedCompiler base suffix after :=
  (Function.update_comm (β := fun k => List (RankInstanceTM.Alphabet k)) source_ne_width suffix after
    (Function.update base .arity width)).trans
    (congrArg (fun t : CompilerTapes => Function.update t (.compiler .source) suffix)
      (Function.update_idem (β := fun k => List (RankInstanceTM.Alphabet k)) (a := .arity) width after base))

private theorem set_header (header after pending : List Bool) :
    Function.update (bisectionTapes header pending) (.source .header) after =
      bisectionTapes after pending := by
  funext k
  cases k with
  | source f => cases f <;> simp [bisectionTapes, Function.update]
  | _ => simp [bisectionTapes, Function.update]

private theorem set_pending (header pending after : List Bool) :
    Function.update (bisectionTapes header pending) (.source .pending) after =
      bisectionTapes header after := by
  funext k
  cases k with
  | source f => cases f <;> simp [bisectionTapes, Function.update]
  | _ => simp [bisectionTapes, Function.update]

private theorem ordinary_step (answer : List Bool → Bool) (l : Label)
    (r : Register) (t : Tapes) (h : l ≠ .search .ask) :
    step answer ⟨some l, r, t⟩ = some (TM2.stepAux (instructions l) r t) := by
  cases l with
  | search l => cases l <;> first | rfl | cases (h rfl)
  | _ => rfl

private theorem prepare_after_compiler (answer : List Bool → Bool) (I : ActualRankEncoding.Instance)
    (signs suffix header : List Bool) :
    step answer (compilerImage (bisectionTapes header []) (RankInstanceTM.final I signs suffix)) =
      some (preparing .trim (RankInstanceTM.final I signs suffix).stk suffix
        (List.replicate I.queries ()) header []) := by
  let base : CompilerTapes := (RankInstanceTM.final I signs suffix).stk
  have hs : stagedCompiler base suffix (List.replicate I.queries ()) = base := by
    change Function.update (Function.update base .arity (base .arity)) (.compiler .source) (base (.compiler .source)) = base
    rw [Function.update_eq_self, Function.update_eq_self]
  change step answer ⟨some .afterCompiler, .compiler { RankInstanceTM.clear with accepted := true },
    tapes base (bisectionTapes header [])⟩ = _
  rw [ordinary_step answer .afterCompiler _ _ (fun h => Label.noConfusion h)]
  simp only [instructions, TM2.stepAux, compilerState, Bool.cond_true, jump, preparing]
  change some (⟨some .trim, .bit none, tapes base (bisectionTapes header [])⟩ : Cfg) =
    some ⟨some .trim, .bit none, tapes (stagedCompiler base suffix (List.replicate I.queries ()))
      (bisectionTapes header [])⟩
  rw [hs]

private theorem trim_step (answer : List Bool → Bool) (base : CompilerTapes)
    (suffix : List Bool) (width : List Unit) (header : List Bool) (discard read : Bool) :
    step answer (preparing .trim base (read :: suffix) width (discard :: header) []) =
      some (preparing .trim base suffix width header []) := by
  unfold preparing
  rw [ordinary_step answer .trim _ _ (fun h => Label.noConfusion h)]
  simp only [instructions, TM2.stepAux, bitState, tapes, read_suffix, List.head?_cons, Option.isSome_some,
    List.tail_cons, Bool.cond_true, jump, updateCompiler, set_suffix, bisectionTapes, updateSearch, set_header]

private theorem trim_end (answer : List Bool → Bool) (base : CompilerTapes)
    (width : List Unit) (header : List Bool) :
    step answer (preparing .trim base [] width header []) =
      some (preparing .loadWidth base [] width header []) := by
  unfold preparing
  rw [ordinary_step answer .trim _ _ (fun h => Label.noConfusion h)]
  simp only [instructions, TM2.stepAux, bitState, tapes, read_suffix, List.head?_nil, Option.isSome_none,
    List.tail_nil, Bool.cond_false, jump, updateCompiler, set_suffix]

private theorem run_trim (answer : List Bool → Bool) (base : CompilerTapes)
    (suffix removed : List Bool) (width : List Unit) (header : List Bool)
    (hlength : suffix.length = removed.length) :
    RunsIn answer (preparing .trim base suffix width (removed ++ header) [])
      (preparing .loadWidth base [] width header []) (suffix.length + 1) := by
  induction suffix generalizing removed with
  | nil =>
    have he : removed = [] := List.length_eq_zero_iff.mp hlength.symm
    subst removed
    exact one (trim_end answer base width header)
  | cons b tail ih =>
    cases removed with
    | nil => simp at hlength
    | cons d tailRemoved =>
      have htail : tail.length = tailRemoved.length := by simpa using hlength
      simpa only [List.cons_append, List.length_cons, Nat.add_left_comm 1 tail.length, Nat.add_assoc] using
        thenRun (one (trim_step answer base tail width (tailRemoved ++ header) d b)) (ih tailRemoved htail)

private theorem width_step (answer : List Bool → Bool) (base : CompilerTapes)
    (width : List Unit) (header pending : List Bool) :
    step answer (preparing .loadWidth base [] (() :: width) header pending) =
      some (preparing .loadWidth base [] width header (false :: pending)) := by
  unfold preparing
  rw [ordinary_step answer .loadWidth _ _ (fun h => Label.noConfusion h)]
  simp only [instructions, TM2.stepAux, bitState, tapes, read_width, List.head?_cons, Option.isSome_some,
    Option.getD_some, List.tail_cons, Bool.cond_true, jump, updateCompiler, set_width, bisectionTapes,
    updateSearch, set_pending]

private theorem width_end (answer : List Bool → Bool) (base : CompilerTapes)
    (header pending : List Bool) :
    step answer (preparing .loadWidth base [] [] header pending) =
      some (preparing (.search .beginRound) base [] [] header pending) := by
  unfold preparing
  rw [ordinary_step answer .loadWidth _ _ (fun h => Label.noConfusion h)]
  simp only [instructions, TM2.stepAux, bitState, tapes, read_width, List.head?_nil, Option.isSome_none,
    Option.getD_some, List.tail_nil, Bool.cond_false, jump, updateCompiler, set_width]

private theorem run_width (answer : List Bool → Bool) (base : CompilerTapes)
    (header pending : List Bool) (n : Nat) :
    RunsIn answer (preparing .loadWidth base [] (List.replicate n ()) header pending)
      (preparing (.search .beginRound) base [] [] header (List.replicate n false ++ pending)) (n + 1) := by
  induction n generalizing pending with
  | zero => exact one (width_end answer base header pending)
  | succ n ih =>
    rw [List.replicate_succ' (a := false)]
    simpa only [List.replicate_succ, List.append_assoc, List.singleton_append,
      Nat.add_left_comm 1 n, Nat.add_assoc] using
      thenRun (one (width_step answer base (List.replicate n ()) header pending)) (ih (false :: pending))

private theorem search_entry (base : CompilerTapes) (header : List Bool) (q : Nat) :
    preparing (.search .beginRound) base [] [] header.reverse (List.replicate q false) =
      searchImage (stagedCompiler base [] []) (RankBisectionTM.start header q) := by
  unfold preparing searchImage RankBisectionTM.start RankBisectionTM.ready RankBisectionTM.config
  congr 1
  funext k
  cases k with
  | search k =>
    cases k with
    | source f => cases f <;> rfl
    | _ => rfl
  | _ => rfl

/-- The machine parses the raw input, drops the old threshold from a
reversed copy, and starts bisection with the original header bits. -/
theorem run_decoded (answer : List Bool → Bool) (I : ActualRankEncoding.Instance)
    (input header signs suffix : List Bool)
    (hraw : RankHeaderTM.readHeader input = some ⟨I.queries, signs,
      ActualRankEncoding.encodeFields (fun i => ActualRankEncoding.encodeCircuit (I.localCircuit i)) ++
        ActualRankEncoding.encodeCircuit I.outputCircuit ++ suffix⟩)
    (hsplit : input = header ++ suffix) (hwidth : I.queries ≤ input.length) :
    ∃ c, Nonempty (EvalsToInTime (step answer) (initList machine input) (some c) (timeBound input.length)) ∧
      step answer c = none ∧ c.stk (.search .output) = RankBisectionTM.searchBits answer header [] I.queries := by
  have hload := run_load answer input
  have hcompile := (RankInstanceTM.compile_layout_cubic I signs suffix hraw).1
  let search := bisectionTapes input.reverse []
  have hc := map_timed_run (compilerImage search) (lift_compiler_step answer search) hcompile
  let base : CompilerTapes := (RankInstanceTM.final I signs suffix).stk
  have htrim := run_trim answer base suffix suffix.reverse (List.replicate I.queries ()) header.reverse
    (List.length_reverse (as := suffix)).symm
  have hreverse : (header ++ suffix).reverse = input.reverse := congrArg List.reverse hsplit.symm
  rw [List.reverse_append] at hreverse
  rw [hreverse] at htrim
  have hprep := thenRun (one (prepare_after_compiler answer I signs suffix input.reverse)) htrim
  have hw := run_width answer base header.reverse [] I.queries
  rw [List.append_nil, search_entry] at hw
  obtain ⟨hrun, hstop, hout⟩ := RankBisectionTM.run_bisection answer header I.queries
  let compiler := stagedCompiler base [] []
  have hs := map_timed_run (searchImage compiler) (lift_search_step answer compiler) hrun
  have hh : header.length ≤ input.length := by simp [hsplit]
  have ht : suffix.length ≤ input.length := by simp [hsplit]
  have hclock : RankBisectionTM.timeBound header [] I.queries ≤
      12 * (input.length + 1) * (2 * input.length + 2) := by
    unfold RankBisectionTM.timeBound
    simp only [List.length_nil]
    apply Nat.mul_le_mul (Nat.mul_le_mul_left 12 (by omega)) (by omega)
  have run := thenRun (thenRun hload hc) (thenRun hprep (thenRun hw (widen hs hclock)))
  refine ⟨_, widen run ?_, search_halts answer compiler hstop, hout⟩
  unfold timeBound
  omega

/-- Malformed words halt before a query and have an empty output. -/
theorem run_rejected (answer : List Bool → Bool) {input : List Bool}
    (h : ActualRankEncoding.readInstance input = none) :
    ∃ c, Nonempty (EvalsToInTime (step answer) (initList machine input) (some c) (timeBound input.length)) ∧
      step answer c = none ∧ c.stk (.search .output) = [] := by
  obtain ⟨p, hr, hp, hreject⟩ := RankInstanceTM.compile_instance_total input
  rw [h] at hreject
  have hl : p.l = none := by
    cases p with
    | mk l r t => cases l with
      | none => rfl
      | some l => cases hp
  let search := bisectionTapes input.reverse []
  have hc := map_timed_run (compilerImage search) (lift_compiler_step answer search) hr
  let done : Cfg := ⟨none, .bit none, tapes p.stk search⟩
  have hs : step answer (compilerImage search p) = some done := by
    unfold compilerImage
    rw [hl]
    change step answer ⟨some .afterCompiler, .compiler p.var, tapes p.stk search⟩ = _
    rw [ordinary_step answer .afterCompiler _ _ (fun h => Label.noConfusion h)]
    simp only [done, instructions, TM2.stepAux, compilerState, hreject, Option.isSome_none, Bool.cond_false]
  refine ⟨done, widen (thenRun (thenRun (run_load answer input) hc) (one hs)) ?_, rfl, rfl⟩
  unfold timeBound
  omega

end NPOracle.RankSearchTM
