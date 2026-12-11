import Theoretical.Rank.RankVerifierTMModel
import Theoretical.Rank.RankWitnessLengthTM
import Theoretical.Rank.RankPairsTM
import Theoretical.Rank.RankSignInstanceTM
import Theoretical.Rank.GlobalRankExpandTM

namespace NPOracle.RankVerifierTM

open Turing StateTransition

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (a b : Cfg) (time : Nat) : Prop := Nonempty (EvalsToInTime step a (some b) time)

private theorem one {a b : Cfg} (h : step a = some b) : RunsIn a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {a b c : Cfg} {p q : Nat} (h : RunsIn a b p) (k : RunsIn b c q) :
    RunsIn a c (p + q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q a b (some c) h k⟩

private theorem widen {a b : Cfg} {p q : Nat} (h : RunsIn a b p) (hp : p ≤ q) : RunsIn a b q := by
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans hp⟩⟩

private theorem compiler_injective : Function.Injective compilerSlot := by
  let back : Stack → Option RankInstanceTM.Stack := fun s => match s with
    | .source => some (.compiler .source)
    | .signs => some (.header .signs)
    | .width => some .arity
    | .program => some .output
    | .compiler k => some k
    | _ => none
  have law (k : RankInstanceTM.Stack) : back (compilerSlot k) = some k := by
    cases k with
    | header k => cases k <;> rfl
    | compiler k => cases k <;> rfl
    | _ => rfl
  intro a b h
  exact Option.some.inj ((law a).symm.trans ((congrArg back h).trans (law b)))

private theorem guard_injective : Function.Injective guardSlot := by
  let back : Stack → Option RankWitnessLengthTM.Stack := fun s => match s with
    | .source => some .threshold
    | .witness => some .witness
    | .guard k => some k
    | _ => none
  have law (k : RankWitnessLengthTM.Stack) : back (guardSlot k) = some k := by cases k <;> rfl
  intro a b h
  exact Option.some.inj ((law a).symm.trans ((congrArg back h).trans (law b)))

private theorem rows_injective : Function.Injective rowsSlot := by
  let back : Stack → Option RankRowsTM.Stack := fun s => match s with
    | .witness => some .witness
    | .width => some .width
    | .program => some (.row .fields)
    | .rows k => some k
    | _ => none
  have law (k : RankRowsTM.Stack) : back (rowsSlot k) = some k := by
    cases k with | row k => cases k <;> rfl | _ => rfl
  intro a b h
  exact Option.some.inj ((law a).symm.trans ((congrArg back h).trans (law b)))

private theorem pairs_injective : Function.Injective pairsSlot := by
  let back : Stack → Option RankPairsTM.Stack := fun s => match s with
    | .witness => some .witness
    | .width => some .width
    | .signs => some .signs
    | .pairs k => some k
    | _ => none
  have law (k : RankPairsTM.Stack) : back (pairsSlot k) = some k := by cases k <;> rfl
  intro a b h
  exact Option.some.inj ((law a).symm.trans ((congrArg back h).trans (law b)))

private theorem signs_injective : Function.Injective signsSlot := by
  let back : Stack → Option RankSignInstanceTM.Stack := fun s => match s with
    | .width => some .rows
    | .program => some .program
    | .signs => some (.row .negative)
    | .signCheck k => some k
    | _ => none
  have law (k : RankSignInstanceTM.Stack) : back (signsSlot k) = some k := by
    cases k with | row k => cases k <;> rfl | _ => rfl
  intro a b h
  exact Option.some.inj ((law a).symm.trans ((congrArg back h).trans (law b)))

private theorem expand_injective : Function.Injective expandSlot := by
  let back : Stack → Option GlobalRankExpandTM.Stack := fun s => match s with
    | .source => some (.header .source)
    | .expand k => some k
    | _ => none
  have law (k : GlobalRankExpandTM.Stack) : back (expandSlot k) = some k := by
    cases k with | header k => cases k <;> rfl | _ => rfl
  intro a b h
  exact Option.some.inj ((law a).symm.trans ((congrArg back h).trans (law b)))

section LiftRun

variable {K Λ σ : Type} {Γ : K → Type} (p : Phase Γ Λ σ)

private def encodeTape (k : K) (t : List (Γ k)) : List (Alphabet (p.slot k)) :=
  cast (congrArg List (p.alphabet k)) t

/-- Only the stacks owned by a phase change during its embedded steps. -/
private noncomputable def place (frame : Tapes) (t : (k : K) → List (Γ k)) : Tapes := by
  classical
  exact fun s => if h : ∃ k, p.slot k = s then h.choose_spec ▸ encodeTape p h.choose (t h.choose) else frame s

private theorem place_here (inj : Function.Injective p.slot) (frame : Tapes) (t : ∀ k, List (Γ k)) (k : K) :
    place p frame t (p.slot k) = encodeTape p k (t k) := by
  let hasSlot : ∃ j, p.slot j = p.slot k := ⟨k, rfl⟩
  unfold place
  rw [dite_eq_left hasSlot]
  have eq (j : K) (e : p.slot j = p.slot k) : (e ▸ encodeTape p j (t j) : List (Alphabet (p.slot k))) =
      encodeTape p k (t k) := by
    obtain rfl := inj e
    rfl
  exact eq _ _

private theorem place_other (frame : Tapes) (t : ∀ k, List (Γ k)) (s : Stack) (h : ¬∃ k, p.slot k = s) :
    place p frame t s = frame s := by simp only [place, dite_eq_right h]

private theorem place_update [DecidableEq K] (inj : Function.Injective p.slot) (frame : Tapes)
    (t : ∀ k, List (Γ k)) (k : K) (w : List (Γ k)) :
    Function.update (place p frame t) (p.slot k) (encodeTape p k w) = place p frame (Function.update t k w) := by
  classical
  funext s
  by_cases hit : ∃ j, p.slot j = s
  · obtain ⟨j, rfl⟩ := hit
    by_cases e : j = k
    · subst j
      simp only [Function.update_self, place_here p inj]
    · rw [Function.update_of_ne (fun h => e (inj h)), place_here p inj, place_here p inj, Function.update_of_ne e]
  · rw [Function.update_of_ne (fun h => hit ⟨k, h.symm⟩), place_other p _ _ _ hit, place_other p _ _ _ hit]

private theorem place_eq (inj : Function.Injective p.slot) (frame : Tapes) (t : ∀ k, List (Γ k))
    (agree : ∀ k, frame (p.slot k) = encodeTape p k (t k)) : place p frame t = frame := by
  classical
  funext s
  by_cases hit : ∃ j, p.slot j = s
  · obtain ⟨j, rfl⟩ := hit
    exact (place_here p inj frame t j).trans (agree j).symm
  · exact place_other p frame t s hit

private noncomputable def image (frame : Tapes) (c : TM2.Cfg Γ Λ σ) : Cfg :=
  ⟨some (c.l.elim p.stop p.label), p.save c.var, place p frame c.stk⟩

private theorem head_encode {A B : Type} (e : A = B) (t : List A) :
    (cast (congrArg List e) t).head?.map (cast e.symm) = t.head? := by cases e; cases t <;> rfl

private theorem tail_encode {A B : Type} (e : A = B) (t : List A) :
    (cast (congrArg List e) t).tail = cast (congrArg List e) t.tail := by cases e; rfl

private theorem cons_encode {A B : Type} (e : A = B) (a : A) (t : List A) :
    cast e a :: cast (congrArg List e) t = cast (congrArg List e) (a :: t) := by cases e; rfl

private theorem embed_aux [DecidableEq K] (inj : Function.Injective p.slot) (reg : ∀ x, p.load (p.save x) = x)
    (frame : Tapes) (q : TM2.Stmt Γ Λ σ) (r : σ) (t : ∀ k, List (Γ k)) :
    TM2.stepAux (lift p q) (p.save r) (place p frame t) = image p frame (TM2.stepAux q r t) := by
  induction q generalizing r t with
  | push k f q ih =>
    simp only [lift, TM2.stepAux, reg, place_here p inj, encodeTape, cons_encode]
    change TM2.stepAux (lift p q) (p.save r)
      (Function.update (place p frame t) (p.slot k) (encodeTape p k (f r :: t k))) = _
    rw [place_update p inj]
    exact ih _ _
  | peek k f q ih =>
    simp only [lift, TM2.stepAux, reg, place_here p inj, encodeTape]
    rw [head_encode (p.alphabet k) (t k)]
    exact ih _ _
  | pop k f q ih =>
    simp only [lift, TM2.stepAux, reg, place_here p inj, encodeTape]
    rw [head_encode (p.alphabet k) (t k), tail_encode (p.alphabet k) (t k)]
    change TM2.stepAux (lift p q) (p.save (f r (t k).head?))
      (Function.update (place p frame t) (p.slot k) (encodeTape p k (t k).tail)) = _
    rw [place_update p inj]
    exact ih _ _
  | load f q ih => simpa only [lift, TM2.stepAux, reg] using ih (f r) t
  | branch f yes no hy hn => cases h : f r <;> simp [lift, TM2.stepAux, reg, h, hy, hn]
  | goto f => simp [lift, TM2.stepAux, image, reg]
  | halt => rfl

private theorem embed_step [DecidableEq K] (inj : Function.Injective p.slot) (reg : ∀ x, p.load (p.save x) = x)
    (code : Λ → TM2.Stmt Γ Λ σ) (ins : ∀ l, instructions (p.label l) = lift p (code l))
    (frame : Tapes) {a b : TM2.Cfg Γ Λ σ} (h : TM2.step code a = some b) :
    step (image p frame a) = some (image p frame b) := by
  cases a with
  | mk label r t =>
    cases label with
    | none => cases h
    | some l =>
      change some (TM2.stepAux (code l) r t) = some b at h
      cases h
      change some (TM2.stepAux (instructions (p.label l)) (p.save r) (place p frame t)) = _
      rw [ins l, embed_aux p inj reg]

end LiftRun

private def loaderTapes (witness input : List Bool) (size : List Unit := []) (reverseInput : List Bool := []) : Tapes
  | .witness => witness
  | .source => input
  | .scratchWidth => size
  | .reversedInput => reverseInput
  | _ => []

private def loading (l : Label) (witness input : List Bool) (size : List Unit := []) (reverseInput : List Bool := []) : Cfg :=
  ⟨some l, .bit none, loaderTapes witness input size reverseInput⟩

local macro "loader_step" : tactic =>
  `(tactic| simp [step, loading, loaderTapes, instructions, readBit, movePacked, popCount, getBit, jump, finish,
    readSizeCode, copyInputCode, restoreInputCode, enterCompiler,
    TM2.step, TM2.stepAux, Function.update] <;> congr <;> funext k <;> cases k <;> rfl)

private def readLabel (global : Bool) : Label := if global then .readGlobalSize else .readSize
private def reverseLabel (global : Bool) (pass : InputPass) : Label :=
  if global then .reverseGlobalPacked pass else .reversePacked pass

private def movingPacked (global : Bool) (pass : InputPass) (unread copied : List Bool) : Cfg :=
  match pass with
  | .toScratch => loading (reverseLabel global pass) unread [] [] copied
  | .toSource => loading (reverseLabel global pass) [] copied [] unread
  | .toWitness => loading (reverseLabel global pass) copied unread

private def movedPacked (global : Bool) (pass : InputPass) (copied : List Bool) : Cfg :=
  match pass with
  | .toScratch => movingPacked global .toSource copied []
  | .toSource => movingPacked global .toWitness copied []
  | .toWitness => loading (readLabel global) copied []

private theorem move_packed_bit (global : Bool) (pass : InputPass) (bit : Bool) (unread copied : List Bool) :
    step (movingPacked global pass (bit :: unread) copied) = some (movingPacked global pass unread (bit :: copied)) := by
  cases global <;> cases pass <;> simp only [movingPacked, reverseLabel, Bool.false_eq_true, ite_false, ite_true] <;> loader_step

private theorem move_packed_end (global : Bool) (pass : InputPass) (copied : List Bool) :
    step (movingPacked global pass [] copied) = some (movedPacked global pass copied) := by
  cases global <;> cases pass <;> simp only [movingPacked, movedPacked, readLabel, reverseLabel,
    Bool.false_eq_true, ite_false, ite_true] <;> loader_step

private theorem move_packed_run (global : Bool) (pass : InputPass) (unread copied : List Bool) :
    RunsIn (movingPacked global pass unread copied) (movedPacked global pass (unread.reverse ++ copied)) (unread.length + 1) := by
  induction unread generalizing copied with
  | nil => exact one (move_packed_end global pass copied)
  | cons bit unread ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append,
      List.length_cons, Nat.add_comm 1 (unread.length + 1)] using
      thenRun (one (move_packed_bit global pass bit unread copied)) (ih (bit :: copied))

private theorem reverse_input (global : Bool) (bits : List Bool) :
    RunsIn (movingPacked global .toScratch bits.reverse []) (loading (readLabel global) bits []) (3 * bits.length + 3) := by
  have first := move_packed_run global .toScratch bits.reverse []
  have middle := move_packed_run global .toSource bits []
  have last := move_packed_run global .toWitness bits.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, movedPacked] at first middle last
  exact widen (thenRun first (thenRun middle last)) (by omega)

/-- The single-tape input convention reverses the initial stack order.
Three bit transfers put the packed word in the verifier's usual order. -/
theorem run_reverse_input (bits : List Bool) :
    Nonempty (EvalsToInTime machine.step (reverseInitialConfig bits) (some (initList machine bits))
      (3 * bits.length + 3)) := by
  change RunsIn _ _ _
  have start_eq : reverseInitialConfig bits = movingPacked false .toScratch bits.reverse [] := by
    unfold reverseInitialConfig initialConfig movingPacked loading
    dsimp only [reverseLabel]
    congr 1
    funext k
    cases k <;> rfl
  have end_eq : initialConfig bits = loading (readLabel false) bits [] := by
    unfold initialConfig loading
    congr 1
    funext k
    cases k <;> rfl
  rw [start_eq, ← initialConfig_eq, end_eq]
  exact reverse_input false bits

theorem run_reverse_global_input (bits : List Bool) :
    Nonempty (EvalsToInTime globalMachine.step (reverseGlobalInitialConfig bits) (some (initList globalMachine bits))
      (3 * bits.length + 3)) := by
  change RunsIn _ _ _
  have start_eq : reverseGlobalInitialConfig bits = movingPacked true .toScratch bits.reverse [] := by
    unfold reverseGlobalInitialConfig initialConfig movingPacked loading
    dsimp only [reverseLabel]
    congr 1
    funext k
    cases k <;> rfl
  have end_eq : globalInitialConfig bits = loading (readLabel true) bits [] := by
    unfold globalInitialConfig initialConfig loading
    dsimp only [readLabel]
    congr 1
    funext k
    cases k <;> rfl
  rw [start_eq, ← globalInitialConfig_eq, end_eq]
  exact reverse_input true bits

private def copyLabel (global : Bool) : Label := if global then .copyGlobalInput else .copyInput
private def restoreLabel (global : Bool) : Label := if global then .restoreGlobalInput else .restoreInput

private def loaded (global : Bool) (witness input : List Bool) : Cfg :=
  if global then ⟨some (.expand (.header .queries)), .expand GlobalRankExpandTM.clear, loaderTapes witness input⟩
  else ⟨some (.compiler (.header .queries)), .compiler RankInstanceTM.clear, loaderTapes witness input⟩

private theorem read_size_bit (global : Bool) (remaining : List Bool) (seen : List Unit) :
    step (loading (readLabel global) (true :: remaining) [] seen) =
      some (loading (readLabel global) remaining [] (() :: seen)) := by
  cases global <;> simp only [readLabel, ite_true, Bool.false_eq_true, ite_false] <;> loader_step

private theorem read_size_end (global : Bool) (remaining : List Bool) (seen : List Unit) :
    step (loading (readLabel global) (false :: remaining) [] seen) = some (loading (copyLabel global) remaining [] seen) := by
  cases global <;> simp only [readLabel, copyLabel, ite_true, Bool.false_eq_true, ite_false] <;> loader_step

private theorem take_input_bit (global b : Bool) (remaining reverseInput : List Bool) (size : List Unit) :
    step (loading (copyLabel global) (b :: remaining) [] (() :: size) reverseInput) =
      some (loading (copyLabel global) remaining [] size (b :: reverseInput)) := by
  cases global <;> simp only [copyLabel, ite_true, Bool.false_eq_true, ite_false] <;> loader_step

private theorem take_input_end (global : Bool) (remaining reverseInput : List Bool) :
    step (loading (copyLabel global) remaining [] [] reverseInput) =
      some (loading (restoreLabel global) remaining [] [] reverseInput) := by
  cases global <;> simp only [copyLabel, restoreLabel, ite_true, Bool.false_eq_true, ite_false] <;> loader_step

private theorem restore_input_bit (global b : Bool) (witness input reverseInput : List Bool) :
    step (loading (restoreLabel global) witness input [] (b :: reverseInput)) =
      some (loading (restoreLabel global) witness (b :: input) [] reverseInput) := by
  cases global <;> simp only [restoreLabel, ite_true, Bool.false_eq_true, ite_false] <;> loader_step

private theorem restore_input_end (global : Bool) (witness input : List Bool) :
    step (loading (restoreLabel global) witness input) = some (loaded global witness input) := by
  cases global <;> simp only [restoreLabel, loaded, ite_true, Bool.false_eq_true, ite_false] <;> loader_step

private theorem read_size_run (global : Bool) (n : Nat) (remaining : List Bool) (seen : List Unit) :
    RunsIn (loading (readLabel global) (ThresholdEncoding.unary n ++ remaining) [] seen)
      (loading (copyLabel global) remaining [] (List.replicate n () ++ seen)) (n + 1) := by
  induction n generalizing seen with
  | zero => exact one (read_size_end global remaining seen)
  | succ n ih =>
    have first := one (read_size_bit global (ThresholdEncoding.unary n ++ remaining) seen)
    have finish := thenRun first (ih (() :: seen))
    rw [List.replicate_succ' (n := n), List.append_assoc, List.singleton_append]
    simpa only [ThresholdEncoding.unary, List.replicate_succ, List.cons_append, Nat.add_comm 1 (n + 1)] using finish

private theorem take_input_run (global : Bool) (input witness reverseInput : List Bool) :
    RunsIn (loading (copyLabel global) (input ++ witness) [] (List.replicate input.length ()) reverseInput)
      (loading (restoreLabel global) witness [] [] (input.reverse ++ reverseInput)) (input.length + 1) := by
  induction input generalizing reverseInput with
  | nil => exact one (take_input_end global witness reverseInput)
  | cons b input ih =>
    have first := one (take_input_bit global b (input ++ witness) reverseInput (List.replicate input.length ()))
    simpa only [List.cons_append, List.length_cons, List.replicate_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.nil_append, Nat.add_comm 1 (input.length + 1)] using thenRun first (ih (b :: reverseInput))

private theorem restore_input_run (global : Bool) (reverseInput witness input : List Bool) :
    RunsIn (loading (restoreLabel global) witness input [] reverseInput)
      (loaded global witness (reverseInput.reverse ++ input)) (reverseInput.length + 1) := by
  induction reverseInput generalizing input with
  | nil => exact one (restore_input_end global witness input)
  | cons b reverseInput ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append, List.length_cons,
      Nat.add_comm 1 (reverseInput.length + 1)] using
      thenRun (one (restore_input_bit global b witness input reverseInput)) (ih (b :: input))

private theorem compiler_initial (input witness : List Bool) :
    image compilerPhase (loaderTapes witness input) (initList RankInstanceTM.machine input) =
      (⟨some (.compiler (.header .queries)), .compiler RankInstanceTM.clear, loaderTapes witness input⟩ : Cfg) := by
  unfold image
  congr 1
  apply place_eq compilerPhase compiler_injective
  intro k
  cases k with
  | header k => cases k <;> rfl
  | compiler k => cases k <;> rfl
  | _ => rfl

private theorem load_prefix (global : Bool) (input witness : List Bool) :
    RunsIn (loading (readLabel global) (pack input witness) []) (loaded global witness input) (3 * input.length + 3) := by
  have header := read_size_run global input.length (input ++ witness) []
  have read := take_input_run global input witness []
  have restore := restore_input_run global input.reverse witness []
  simp only [List.append_nil] at header read
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at restore
  have run := widen (q := 3 * input.length + 3) (thenRun header (thenRun read restore)) (by omega)
  simpa only [pack, List.append_assoc] using run

private theorem load_pack (input witness : List Bool) :
    RunsIn (initList machine (pack input witness)) (image compilerPhase (loaderTapes witness input) (initList RankInstanceTM.machine input))
      (3 * input.length + 3) := by
  rw [← initialConfig_eq, compiler_initial]
  have start_eq : initialConfig (pack input witness) = loading .readSize (pack input witness) [] := by
    unfold initialConfig loading
    congr 1
    funext k
    cases k <;> rfl
  rw [start_eq]
  exact load_prefix false input witness

private theorem compile_lift (frame : Tapes) {a b : RankInstanceTM.Cfg}
    (h : RankInstanceTM.machine.step a = some b) : step (image compilerPhase frame a) = some (image compilerPhase frame b) :=
  embed_step compilerPhase compiler_injective (fun _ => rfl) RankInstanceTM.instructions (fun _ => rfl) frame h

private theorem guard_lift (frame : Tapes) {a b : RankWitnessLengthTM.Cfg}
    (h : RankWitnessLengthTM.machine.step a = some b) : step (image guardPhase frame a) = some (image guardPhase frame b) :=
  embed_step guardPhase guard_injective (fun _ => rfl) RankWitnessLengthTM.instructions (fun _ => rfl) frame h

private theorem rows_lift (frame : Tapes) {a b : RankRowsTM.Cfg}
    (h : RankRowsTM.machine.step a = some b) : step (image rowsPhase frame a) = some (image rowsPhase frame b) :=
  embed_step rowsPhase rows_injective (fun _ => rfl) RankRowsTM.instructions (fun _ => rfl) frame h

private theorem pairs_lift (frame : Tapes) {a b : RankPairsTM.Cfg}
    (h : RankPairsTM.machine.step a = some b) : step (image pairsPhase frame a) = some (image pairsPhase frame b) :=
  embed_step pairsPhase pairs_injective (fun _ => rfl) RankPairsTM.instructions (fun _ => rfl) frame h

private theorem signs_lift (frame : Tapes) {a b : RankSignInstanceTM.Cfg}
    (h : RankSignInstanceTM.machine.step a = some b) : step (image signsPhase frame a) = some (image signsPhase frame b) :=
  embed_step signsPhase signs_injective (fun _ => rfl) RankSignInstanceTM.instructions (fun _ => rfl) frame h

private theorem place_agrees {K Λ σ : Type} {Γ : K → Type} (p : Phase Γ Λ σ)
    (inj : Function.Injective p.slot) (frame dest : Tapes) (t : ∀ k, List (Γ k))
    (inside : ∀ k, dest (p.slot k) = encodeTape p k (t k))
    (outside : ∀ s, (¬∃ k, p.slot k = s) → dest s = frame s) : place p frame t = dest := by
  classical
  funext s
  by_cases hit : ∃ k, p.slot k = s
  · obtain ⟨k, rfl⟩ := hit
    exact (place_here p inj frame t k).trans (inside k).symm
  · exact (place_other p frame t s hit).trans (outside s hit).symm

private def compiledTapes (I : ActualRankEncoding.Instance) (signs threshold witness : List Bool) : Tapes
  | .witness => witness
  | .source => threshold
  | .width => List.replicate I.queries ()
  | .signs => signs
  | .program => RankInstanceTM.instanceCode I
  | _ => []

private theorem compiler_final_tapes (I : ActualRankEncoding.Instance) (input signs threshold witness : List Bool) :
    (image compilerPhase (loaderTapes witness input) (RankInstanceTM.final I signs threshold)).stk =
      compiledTapes I signs threshold witness := by
  apply place_agrees compilerPhase compiler_injective
  · intro k
    cases k with
    | header k => cases k <;> rfl
    | compiler k => cases k <;> rfl
    | _ => rfl
  · intro s h
    cases s with
    | source => exact False.elim (h ⟨.compiler .source, rfl⟩)
    | signs => exact False.elim (h ⟨.header .signs, rfl⟩)
    | width => exact False.elim (h ⟨.arity, rfl⟩)
    | program => exact False.elim (h ⟨.output, rfl⟩)
    | _ => rfl

private def widthTapes (frame : Tapes) (width scratch guard : List Unit) : Tapes
  | .width => width
  | .scratchWidth => scratch
  | .guard .width => guard
  | k => frame k

private def widthCfg (l : Label) (frame : Tapes) (width scratch guard : List Unit) : Cfg :=
  ⟨some l, .bit none, widthTapes frame width scratch guard⟩

local macro "width_step" : tactic =>
  `(tactic| simp [step, widthCfg, widthTapes, instructions, jump, popCount, getBit, TM2.step, TM2.stepAux,
    Function.update] <;> congr <;> funext k <;> cases k with
    | guard k => cases k <;> rfl
    | _ => rfl)

private theorem copy_width_bit (frame : Tapes) (width scratch guard : List Unit) :
    step (widthCfg .copyWidth frame (() :: width) scratch guard) =
      some (widthCfg .copyWidth frame width (() :: scratch) (() :: guard)) := by width_step

private theorem copy_width_end (frame : Tapes) (scratch guard : List Unit) :
    step (widthCfg .copyWidth frame [] scratch guard) = some (widthCfg .restoreWidth frame [] scratch guard) := by width_step

private theorem restore_width_bit (frame : Tapes) (width scratch guard : List Unit) :
    step (widthCfg .restoreWidth frame width (() :: scratch) guard) =
      some (widthCfg .restoreWidth frame (() :: width) scratch guard) := by width_step

private theorem restore_width_end (frame : Tapes) (width guard : List Unit) :
    step (widthCfg .restoreWidth frame width [] guard) =
      some (⟨some (.guard .stripZeros), .guard RankWitnessLengthTM.clear, widthTapes frame width [] guard⟩ : Cfg) := by
  width_step

private theorem replicate_push (n : Nat) (xs : List Unit) :
    List.replicate n () ++ () :: xs = List.replicate (n + 1) () ++ xs := by
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem copy_width_run (frame : Tapes) (n : Nat) (scratch guard : List Unit) :
    RunsIn (widthCfg .copyWidth frame (List.replicate n ()) scratch guard)
      (widthCfg .restoreWidth frame [] (List.replicate n () ++ scratch) (List.replicate n () ++ guard)) (n + 1) := by
  induction n generalizing scratch guard with
  | zero => exact one (copy_width_end frame scratch guard)
  | succ n ih =>
    have run := thenRun (one (copy_width_bit frame (List.replicate n ()) scratch guard)) (ih (() :: scratch) (() :: guard))
    simpa only [replicate_push, List.replicate_succ, Nat.add_comm 1 (n + 1)] using run

private theorem restore_width_run (frame : Tapes) (n : Nat) (width guard : List Unit) :
    RunsIn (widthCfg .restoreWidth frame width (List.replicate n ()) guard)
      (⟨some (.guard .stripZeros), .guard RankWitnessLengthTM.clear,
        widthTapes frame (List.replicate n () ++ width) [] guard⟩ : Cfg) (n + 1) := by
  induction n generalizing width with
  | zero => exact one (restore_width_end frame width guard)
  | succ n ih =>
    have run := thenRun (one (restore_width_bit frame width (List.replicate n ()) guard)) (ih (() :: width))
    simpa only [replicate_push, List.replicate_succ, Nat.add_comm 1 (n + 1)] using run

private def guardFrame (I : ActualRankEncoding.Instance) (signs threshold witness : List Bool) : Tapes :=
  widthTapes (compiledTapes I signs threshold witness) (List.replicate I.queries ()) [] (List.replicate I.queries ())

private theorem compiler_enter_guard (I : ActualRankEncoding.Instance) (input signs threshold witness : List Bool) :
    RunsIn (image compilerPhase (loaderTapes witness input) (RankInstanceTM.final I signs threshold))
      (image guardPhase (guardFrame I signs threshold witness) (RankWitnessLengthTM.start I.queries threshold witness))
      (2 * I.queries + 3) := by
  let n := I.queries
  let frame := compiledTapes I signs threshold witness
  have enter : step (image compilerPhase (loaderTapes witness input) (RankInstanceTM.final I signs threshold)) =
      some (widthCfg .copyWidth frame (List.replicate n ()) [] []) := by
    have ht := compiler_final_tapes I input signs threshold witness
    change place compilerPhase (loaderTapes witness input) (RankInstanceTM.final I signs threshold).stk = frame at ht
    simp only [image, RankInstanceTM.final, Option.elim, compilerPhase, step, TM2.step, instructions, TM2.stepAux, jump]
    change some (⟨some .copyWidth, .bit none,
      place compilerPhase (loaderTapes witness input) (RankInstanceTM.final I signs threshold).stk⟩ : Cfg) = _
    rw [ht]
    congr 2
    funext k
    cases k with | guard k => cases k <;> rfl | _ => rfl
  have copy := copy_width_run frame n [] []
  have restore := restore_width_run frame n [] (List.replicate n ())
  simp only [List.append_nil] at copy restore
  have target : image guardPhase (guardFrame I signs threshold witness) (RankWitnessLengthTM.start I.queries threshold witness) =
      (⟨some (.guard .stripZeros), .guard RankWitnessLengthTM.clear, guardFrame I signs threshold witness⟩ : Cfg) := by
    unfold image
    congr 1
    apply place_eq guardPhase guard_injective
    intro k
    cases k <;> rfl
  rw [target]
  exact widen (thenRun (one enter) (thenRun copy restore)) (by dsimp only [n]; omega)

private def halted (ok : Bool) (frame : Tapes) : Cfg :=
  ⟨none, .result ok, Function.update frame .answer (ok :: frame .answer)⟩

private theorem guard_tapes_on_success (I : ActualRankEncoding.Instance) (signs threshold witness : List Bool)
    (c : TM2.Cfg RankWitnessLengthTM.Alphabet RankWitnessLengthTM.Label RankWitnessLengthTM.Register)
    (hw : RankWitnessLengthTM.witnessTape c = witness) (s : Stack)
    (source : s ≠ .source) (privateTape : ∀ k, s ≠ .guard k) :
    (image guardPhase (guardFrame I signs threshold witness) c).stk s = compiledTapes I signs threshold witness s := by
  by_cases key : s = .witness
  · subst s
    exact (place_here guardPhase guard_injective _ c.stk .witness).trans hw
  · have outside : ¬∃ k, guardPhase.slot k = s := by
      rintro ⟨k, rfl⟩
      cases k
      · exact source rfl
      · exact privateTape .width rfl
      · exact privateTape .widthScratch rfl
      · exact privateTape .counter rfl
      · exact privateTape .borrowScratch rfl
      · exact key rfl
      · exact privateTape .scanned rfl
    apply (place_other guardPhase _ c.stk s outside).trans
    cases s with
    | source => exact False.elim (source rfl)
    | guard k => exact False.elim (privateTape k rfl)
    | _ => rfl

private theorem rows_tapes (I : ActualRankEncoding.Instance) (signs threshold witness : List Bool) (frame : Tapes)
    (agrees : ∀ s, s ≠ .source → (∀ k, s ≠ .guard k) → frame s = compiledTapes I signs threshold witness s) :
    place rowsPhase frame (RankRowsTM.start I.queries (RankInstanceTM.instanceCode I) witness).stk = frame := by
  apply place_eq rowsPhase rows_injective
  intro k
  rw [agrees _]
  · cases k with
    | row k => cases k with | evaluator k => cases k <;> rfl | _ => rfl
    | _ => rfl
  · cases k with | row k => cases k <;> intro h <;> cases h | _ => intro h; cases h
  · intro q
    cases k with
    | row k => cases k <;> intro h <;> cases h
    | _ => intro h; cases h

private theorem pairs_tapes (I : ActualRankEncoding.Instance) (signs threshold witness : List Bool) (frame : Tapes)
    (agrees : ∀ s, s ≠ .source → (∀ k, s ≠ .guard k) → frame s = compiledTapes I signs threshold witness s) :
    place pairsPhase frame (RankPairsTM.start I.queries signs witness).stk = frame := by
  apply place_eq pairsPhase pairs_injective
  intro k
  rw [agrees _]
  · cases k with | pair k => cases k <;> rfl | _ => rfl
  · cases k <;> intro h <;> cases h
  · intro q; cases k <;> intro h <;> cases h

private theorem signs_tapes (I : ActualRankEncoding.Instance) (signs threshold witness : List Bool) (frame : Tapes)
    (agrees : ∀ s, s ≠ .source → (∀ k, s ≠ .guard k) → frame s = compiledTapes I signs threshold witness s) :
    place signsPhase frame (RankSignInstanceTM.start I.queries (RankInstanceTM.instanceCode I) signs).stk = frame := by
  apply place_eq signsPhase signs_injective
  intro k
  rw [agrees _]
  · cases k with
    | row k => cases k with
      | part b => cases b <;> rfl
      | coordinate k => cases k with
        | row k => cases k with | evaluator k => cases k <;> rfl | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  · cases k with | row k => cases k <;> intro h <;> cases h | _ => intro h; cases h
  · intro q
    cases k with
    | row k => cases k <;> intro h <;> cases h
    | _ => intro h; cases h

private theorem finish_rows (frame : Tapes) (I : ActualRankEncoding.Instance) (witness : List Bool) (v : RankRowsTM.Verdict)
    (h : place rowsPhase frame (RankRowsTM.start I.queries (RankInstanceTM.instanceCode I) witness).stk = frame) :
    step (image rowsPhase frame (RankRowsTM.final I.queries (RankInstanceTM.instanceCode I) witness v)) =
      some (if v.okay then (⟨some (.pairs .outer), .pairs (RankPairsTM.status true), frame⟩ : Cfg) else halted false frame) := by
  have same : image rowsPhase frame (RankRowsTM.final I.queries (RankInstanceTM.instanceCode I) witness v) =
      (⟨some .afterRows, .rows (RankRowsTM.status v), frame⟩ : Cfg) := by
    change (⟨some .afterRows, .rows (RankRowsTM.status v),
      place rowsPhase frame (RankRowsTM.start I.queries (RankInstanceTM.instanceCode I) witness).stk⟩ : Cfg) = _
    rw [h]
  rw [same]
  cases ok : v.okay <;> simp [step, instructions, rowsPhase, RankRowsTM.status, ok, jump, finish, halted]

private theorem finish_pairs (frame : Tapes) (n : Nat) (signs witness : List Bool) (ok : Bool)
    (h : place pairsPhase frame (RankPairsTM.start n signs witness).stk = frame) :
    step (image pairsPhase frame (RankPairsTM.final n signs witness ok)) =
      some (if ok then (⟨some (.signCheck .copyWidth), .signCheck (RankSignInstanceTM.status true), frame⟩ : Cfg)
        else halted false frame) := by
  have eq : (RankPairsTM.final n signs witness ok).stk = (RankPairsTM.start n signs witness).stk := by
    funext k
    cases k with | pair k => cases k <;> rfl | _ => rfl
  have same : image pairsPhase frame (RankPairsTM.final n signs witness ok) =
      (⟨some .afterPairs, .pairs (RankPairsTM.status ok), frame⟩ : Cfg) := by
    change (⟨some .afterPairs, .pairs (RankPairsTM.status ok), place pairsPhase frame (RankPairsTM.final n signs witness ok).stk⟩ : Cfg) = _
    rw [eq, h]
  rw [same]
  cases ok <;> rfl

private theorem finish_signs (frame : Tapes) (I : ActualRankEncoding.Instance) (ok : Bool) :
    step (image signsPhase frame (RankSignInstanceTM.final I ok)) =
      some (halted ok (image signsPhase frame (RankSignInstanceTM.final I ok)).stk) := by cases ok <;> rfl

private theorem finish_compiler_reject (frame : Tapes) (c : RankInstanceTM.Cfg)
    (halt : RankInstanceTM.machine.step c = none) (reject : (show RankInstanceTM.Register from c.var).accepted = false) :
    step (image compilerPhase frame c) = some (halted false (image compilerPhase frame c).stk) := by
  cases c with
  | mk l r t =>
    cases l with
    | some l => cases halt
    | none =>
      change (show RankInstanceTM.Register from r).accepted = false at reject
      simp [step, image, compilerPhase, Option.elim, instructions, finish, halted, reject]

private theorem finish_guard (frame : Tapes) (c : RankWitnessLengthTM.Cfg)
    (halt : RankWitnessLengthTM.machine.step c = none) :
    step (image guardPhase frame c) = some (if RankWitnessLengthTM.accepted c then
      (⟨some (.rows .next), .rows (RankRowsTM.status RankRowsTM.initial), (image guardPhase frame c).stk⟩ : Cfg)
      else halted false (image guardPhase frame c).stk) := by
  cases c with
  | mk l r t =>
    cases l with
    | some l => cases halt
    | none => cases h : r.accepted <;> simp [step, image, guardPhase, Option.elim, instructions, jump, finish, halted,
      RankWitnessLengthTM.accepted, h]

private theorem run_contents (I : ActualRankEncoding.Instance) (signs threshold witness : List Bool) (frame : Tapes)
    (agrees : ∀ s, s ≠ .source → (∀ k, s ≠ .guard k) → frame s = compiledTapes I signs threshold witness s)
    (hSigns : signs.length = 2 * (I.queries * I.queries)) (hs : ThresholdEncoding.readSigns I.queries signs = I.signs)
    (hK : I.threshold < 2 ^ I.queries) (hWitness : witness.length = (I.threshold + 1) * I.queries) :
    ∃ c, RunsIn ⟨some (.rows .next), .rows (RankRowsTM.status RankRowsTM.initial), frame⟩ c
      (RankRowsTM.timeBound I (I.threshold + 1) + RankPairsTM.timeBound I.queries (I.threshold + 1) +
        RankSignInstanceTM.timeBound I + 3) ∧
      step c = none ∧ accepted c = ActualRankEncoding.checkInstance I witness := by
  let n := I.queries
  let k := I.threshold
  let pairOkay := RankPairsTM.chronologicalTest (ThresholdEncoding.readSigns n signs)
    (ThresholdEncoding.readTable (rows := k + 1) witness)
  let signsOkay := ActualRankEncoding.respectsBit I
  have rowTapes := rows_tapes I signs threshold witness frame agrees
  have pairTapes := pairs_tapes I signs threshold witness frame agrees
  have signTapes := signs_tapes I signs threshold witness frame agrees
  obtain ⟨v, rRun, rCheck⟩ := RankRowsTM.run_raw_rows_final I k witness hK hWitness
  have verdict : (v.okay && pairOkay && signsOkay) = ActualRankEncoding.checkInstance I witness := by
    have checks : (v.okay && pairOkay) = ThresholdEncoding.checkWitness k I.signs I.outputCircuit.eval
        (ActualRankEncoding.certifiedBit I) witness := by
      rw [rCheck]
      simp only [pairOkay, n, k, hs, ThresholdEncoding.checkWitness, hK, hWitness, and_self, ite_true,
        RankRowsTM.check_split, RankPairsTM.chronologicalTest]
    rw [checks]
    cases sign : signsOkay <;> simp [ActualRankEncoding.checkInstance, signsOkay, sign, k]
  have rowsRun := map_timed_run (image rowsPhase frame) (fun _ _ => rows_lift frame) rRun
  have rowsStart : image rowsPhase frame (RankRowsTM.start n (RankInstanceTM.instanceCode I) witness) =
      (⟨some (.rows .next), .rows (RankRowsTM.status RankRowsTM.initial), frame⟩ : Cfg) := by
    change (⟨some (.rows .next), .rows (RankRowsTM.status RankRowsTM.initial),
      place rowsPhase frame (RankRowsTM.start n (RankInstanceTM.instanceCode I) witness).stk⟩ : Cfg) = _
    rw [rowTapes]
  rw [rowsStart] at rowsRun
  have afterRows := one (finish_rows frame I witness v rowTapes)
  cases hv : v.okay with
  | false =>
    simp only [hv, ite_false, Bool.false_eq_true] at afterRows
    refine ⟨halted false frame, widen (thenRun rowsRun afterRows) (by dsimp only [k, n]; omega), rfl, ?_⟩
    simpa only [hv, Bool.false_and, accepted, halted] using verdict
  | true =>
    simp only [hv, ite_true] at afterRows
    have pRun : Nonempty (EvalsToInTime RankPairsTM.machine.step (RankPairsTM.start n signs witness)
        (some (RankPairsTM.final n signs witness pairOkay)) (RankPairsTM.timeBound n (k + 1))) :=
      RankPairsTM.run_raw_pairs_final k signs witness hSigns hK hWitness
    have pairsRun := map_timed_run (image pairsPhase frame) (fun _ _ => pairs_lift frame) pRun
    have pairsStart : image pairsPhase frame (RankPairsTM.start n signs witness) =
        (⟨some (.pairs .outer), .pairs (RankPairsTM.status true), frame⟩ : Cfg) := by
      change (⟨some (.pairs .outer), .pairs (RankPairsTM.status true),
        place pairsPhase frame (RankPairsTM.start n signs witness).stk⟩ : Cfg) = _
      rw [pairTapes]
    rw [pairsStart] at pairsRun
    have afterPairs := one (finish_pairs frame n signs witness pairOkay pairTapes)
    have first := thenRun rowsRun (thenRun afterRows pairsRun)
    cases hp : pairOkay with
    | false =>
      simp only [hp, ite_false, Bool.false_eq_true] at afterPairs
      rw [hp] at first
      refine ⟨halted false frame, widen (thenRun first afterPairs) (by dsimp only [k, n]; omega), rfl, ?_⟩
      simpa only [hv, hp, Bool.true_and, Bool.false_and, accepted, halted] using verdict
    | true =>
      simp only [hp, ite_true] at afterPairs
      rw [hp] at first
      have sRun := RankSignInstanceTM.run_instance I signs hSigns hs
      have signsRun := map_timed_run (image signsPhase frame) (fun _ _ => signs_lift frame) sRun
      have signsStart : image signsPhase frame (RankSignInstanceTM.start n (RankInstanceTM.instanceCode I) signs) =
          (⟨some (.signCheck .copyWidth), .signCheck (RankSignInstanceTM.status true), frame⟩ : Cfg) := by
        change (⟨some (.signCheck .copyWidth), .signCheck (RankSignInstanceTM.status true),
          place signsPhase frame (RankSignInstanceTM.start n (RankInstanceTM.instanceCode I) signs).stk⟩ : Cfg) = _
        rw [signTapes]
      rw [signsStart] at signsRun
      let ending := halted signsOkay (image signsPhase frame (RankSignInstanceTM.final I signsOkay)).stk
      have afterSigns := one (finish_signs frame I signsOkay)
      have all := thenRun first (thenRun afterPairs (thenRun signsRun afterSigns))
      refine ⟨ending, widen all (by dsimp only [k, n]; omega), rfl, ?_⟩
      simpa only [hv, hp, Bool.true_and, ending, accepted, halted] using verdict

private theorem guard_clock {width threshold L w : Nat} (hw : width ≤ L) (ht : threshold ≤ L) :
    RankWitnessLengthTM.timeBound width threshold w ≤ RankWitnessLengthTM.timeBound L L w := by
  have scale : (4 * width + 6) * (w + 1) ≤ (4 * L + 6) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
  unfold RankWitnessLengthTM.timeBound
  omega

private theorem run_loaded (input witness : List Bool) :
    ∃ c, RunsIn (loaded false witness input) c (verificationTime input.length witness.length) ∧
      step c = none ∧ accepted c = ActualRankEncoding.checkEncoding input witness := by
  let frame := loaderTapes witness input
  have rowPos := Nat.two_pow_pos (7 * input.length + 18)
  have pairPos := Nat.two_pow_pos (4 * input.length + 7)
  have signPos := Nat.two_pow_pos (10 * input.length + 26)
  have entry : loaded false witness input = image compilerPhase frame (initList RankInstanceTM.machine input) :=
    (compiler_initial input witness).symm
  rw [entry]
  cases hd : ActualRankEncoding.readInstance input with
  | none =>
    obtain ⟨c, cRun, cHalt, cReject⟩ := RankInstanceTM.reject_decoded_instance_cubic hd
    have compiled := map_timed_run (image compilerPhase frame) (fun _ _ => compile_lift frame) cRun
    have ends := one (finish_compiler_reject frame c cHalt cReject)
    refine ⟨_, widen (thenRun compiled ends) (by unfold verificationTime; omega), rfl, ?_⟩
    simp [accepted, halted, ActualRankEncoding.checkEncoding, hd]
  | some I =>
    obtain ⟨signs, threshold, length, hSigns, hThreshold, ht, cRun, _⟩ := RankInstanceTM.compile_decoded_instance_with_tapes hd
    have compiled := map_timed_run (image compilerPhase frame) (fun _ _ => compile_lift frame) cRun
    have switch := compiler_enter_guard I input signs threshold witness
    let preGuard := guardFrame I signs threshold witness
    obtain ⟨g, gRun, gHalt, gVerdict, gWitness⟩ := RankWitnessLengthTM.witness_length_tm I.queries threshold witness
    have guarded := map_timed_run (image guardPhase preGuard) (fun _ _ => guard_lift preGuard) gRun
    have first := thenRun compiled (thenRun switch guarded)
    have width := ActualRankEncoding.readInstance_nodes hd
    have hn : I.queries ≤ input.length := by omega
    have guardBudget := guard_clock (w := witness.length) hn ht
    have afterGuard := one (finish_guard preGuard g gHalt)
    by_cases fit : RankWitnessLengthTM.fits I.queries threshold witness
    · have passed : RankWitnessLengthTM.accepted g = true := gVerdict.trans (decide_eq_true fit)
      have hw := gWitness passed
      have agree := guard_tapes_on_success I signs threshold witness g hw
      simp only [RankWitnessLengthTM.fits, hThreshold] at fit
      have rBound := RankRowsTM.decoded_rows_clock hd fit.1
      have pBound := RankPairsTM.decoded_pairs_clock hd fit.1
      have sBound := RankSignInstanceTM.decoded_sign_clock hd
      simp only [passed, ite_true] at afterGuard
      obtain ⟨c, run, halt, semantics⟩ := run_contents I signs threshold witness
        (image guardPhase preGuard g).stk agree length hSigns fit.1 fit.2
      have all := thenRun first (thenRun afterGuard run)
      exact ⟨c, widen all (by unfold verificationTime; omega), halt,
        by simpa [ActualRankEncoding.checkEncoding, hd] using semantics⟩
    · have failed : RankWitnessLengthTM.accepted g = false := gVerdict.trans (decide_eq_false_iff_not.mpr fit)
      simp only [failed, Bool.false_eq_true, ite_false] at afterGuard
      simp only [RankWitnessLengthTM.fits, hThreshold] at fit
      refine ⟨_, widen (thenRun first afterGuard) (by unfold verificationTime; omega), rfl, ?_⟩
      cases h : ActualRankEncoding.respectsBit I <;>
        simp [accepted, halted, ActualRankEncoding.checkEncoding, hd, ActualRankEncoding.checkInstance, h,
          ThresholdEncoding.checkWitness, fit]

/-- A single finite TM2 decides the original encoded witness predicate
on the packed instance and witness, including malformed instances. -/
theorem run_verifier (input witness : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine (pack input witness)) (some c) (timeBound input.length witness.length)) ∧
      machine.step c = none ∧ accepted c = ActualRankEncoding.checkEncoding input witness := by
  obtain ⟨c, verify, halt, eq⟩ := run_loaded input witness
  have load := load_pack input witness
  rw [compiler_initial] at load
  exact ⟨c, thenRun load verify, halt, eq⟩

private theorem expand_lift (frame : Tapes) {a b : GlobalRankExpandTM.Cfg}
    (h : GlobalRankExpandTM.machine.step a = some b) : step (image expandPhase frame a) = some (image expandPhase frame b) :=
  embed_step expandPhase expand_injective (fun _ => rfl) GlobalRankExpandTM.instructions (fun _ => rfl) frame h

private theorem expand_initial (input witness : List Bool) :
    image expandPhase (loaderTapes witness input) (initList GlobalRankExpandTM.machine input) = loaded true witness input := by
  unfold image
  change (⟨some (.expand (.header .queries)), .expand GlobalRankExpandTM.clear,
      place expandPhase (loaderTapes witness input) (initList GlobalRankExpandTM.machine input).stk⟩ : Cfg) =
    ⟨some (.expand (.header .queries)), .expand GlobalRankExpandTM.clear, loaderTapes witness input⟩
  congr 1
  apply place_eq expandPhase expand_injective
  intro k
  cases k with | header k => cases k <;> rfl | _ => rfl

private theorem load_global_pack (input witness : List Bool) :
    RunsIn (initList globalMachine (pack input witness))
      (image expandPhase (loaderTapes witness input) (initList GlobalRankExpandTM.machine input)) (3 * input.length + 3) := by
  rw [expand_initial]
  have start_eq : initList globalMachine (pack input witness) = loading .readGlobalSize (pack input witness) [] := by
    unfold initList loading
    congr 1
    funext k
    cases k <;> rfl
  rw [start_eq]
  exact load_prefix true input witness

private def expandedFrame (witness data : List Bool) (arity : List Unit) : Tapes
  | .expand .arity => arity
  | k => loaderTapes witness data [] [] k

private theorem expand_final_tapes (input witness : List Bool) (h : RankHeaderTM.Header) :
    (image expandPhase (loaderTapes witness input) (GlobalRankExpandTM.final h)).stk =
      expandedFrame witness (GlobalRankEncoding.expandedHeader h) (List.replicate h.queries ()) := by
  apply place_agrees expandPhase expand_injective
  · intro k
    cases k with | header k => cases k <;> rfl | _ => rfl
  · intro s hs
    cases s with
    | source => exact False.elim (hs ⟨.header .source, rfl⟩)
    | expand k =>
      cases k with
      | arity => exact False.elim (hs ⟨.arity, rfl⟩)
      | _ => rfl
    | _ => rfl

private def clearingExpand (witness data : List Bool) (arity : List Unit) : Cfg :=
  ⟨some .clearExpand, .bit none, expandedFrame witness data arity⟩

private theorem clear_expand_run (witness data : List Bool) (n : Nat) :
    RunsIn (clearingExpand witness data (List.replicate n ())) (loaded false witness data) (n + 1) := by
  induction n with
  | zero =>
    apply one
    simp only [step, clearingExpand, TM2.step, instructions, popCount, TM2.stepAux, expandedFrame, List.replicate_zero,
      List.head?_nil, Option.isSome_none, getBit, Option.getD_some, Bool.cond_false, enterCompiler, jump, loaded,
      Bool.false_eq_true, ite_false]
    congr 2
    funext k
    cases k with | expand k => cases k <;> rfl | _ => rfl
  | succ n ih =>
    have first : step (clearingExpand witness data (() :: List.replicate n ())) =
        some (clearingExpand witness data (List.replicate n ())) := by
      simp only [step, clearingExpand, TM2.step, instructions, popCount, TM2.stepAux, expandedFrame,
        List.head?_cons, Option.isSome_some, getBit, Option.getD_some, Bool.cond_true, jump]
      congr 2
      funext k
      cases k with | expand k => cases k <;> rfl | _ => rfl
    simpa only [List.replicate_succ, Nat.add_comm 1 (n + 1)] using thenRun (one first) ih

private theorem expanded_to_compiler (input witness : List Bool) (h : RankHeaderTM.Header) :
    RunsIn (image expandPhase (loaderTapes witness input) (GlobalRankExpandTM.final h))
      (loaded false witness (GlobalRankEncoding.expandedHeader h)) (h.queries + 2) := by
  have tapes := expand_final_tapes input witness h
  have first : step (image expandPhase (loaderTapes witness input) (GlobalRankExpandTM.final h)) =
      some (clearingExpand witness (GlobalRankEncoding.expandedHeader h) (List.replicate h.queries ())) := by
    change some (⟨some .clearExpand, .bit none, (image expandPhase (loaderTapes witness input) (GlobalRankExpandTM.final h)).stk⟩ : Cfg) = _
    rw [tapes]
    rfl
  exact widen (thenRun (one first) (clear_expand_run witness (GlobalRankEncoding.expandedHeader h) h.queries)) (by omega)

private theorem expand_reject (frame : Tapes) {c : GlobalRankExpandTM.Cfg} (halt : GlobalRankExpandTM.machine.step c = none)
    (reject : c.var.accepted = false) : step (image expandPhase frame c) = some (halted false (image expandPhase frame c).stk) := by
  cases c with
  | mk l r t =>
    cases l with
    | some l => cases halt
    | none =>
      change r.accepted = false at reject
      simp [step, image, expandPhase, Option.elim, instructions, finish, halted, reject]

/-- The global entry of the verifier processes an original `ALT_bin`
instance and certificate, with expansion and checking on the same machine. -/
theorem run_global_verifier (input witness : List Bool) :
    ∃ c, Nonempty (EvalsToInTime globalMachine.step (initList globalMachine (pack input witness)) (some c)
        (globalTimeBound input.length (GlobalRankEncoding.expand input).length witness.length)) ∧
      globalMachine.step c = none ∧ accepted c = GlobalRankEncoding.checkEncoding input witness := by
  let frame := loaderTapes witness input
  have load := load_global_pack input witness
  change ∃ c, RunsIn _ c _ ∧ step c = none ∧ _
  cases hdr : RankHeaderTM.readHeader input with
  | none =>
    obtain ⟨c, run, halt, _, rejects⟩ := GlobalRankExpandTM.run_expand input
    have converted := map_timed_run (image expandPhase frame) (fun _ _ => expand_lift frame) run
    have no : c.var.accepted = false := by simpa only [hdr, Option.isSome_none] using rejects
    have all := thenRun load (thenRun converted (one (expand_reject frame halt no)))
    exact ⟨_, widen all (by unfold globalTimeBound; omega), rfl,
      by simp [accepted, halted, GlobalRankEncoding.checkEncoding, GlobalRankEncoding.readInstance, hdr]⟩
  | some h =>
    have expand := GlobalRankExpandTM.run_expand_success hdr
    have converted := map_timed_run (image expandPhase frame) (fun _ _ => expand_lift frame) expand
    have eq : GlobalRankEncoding.expand input = GlobalRankEncoding.expandedHeader h := by
      simp [GlobalRankEncoding.expand, hdr]
    have enter := expanded_to_compiler input witness h
    obtain ⟨c, run, halt, test⟩ := run_loaded (GlobalRankEncoding.expand input) witness
    rw [eq] at run
    have count := (RankHeaderTM.read_header_success hdr).2
    have all := thenRun load (thenRun converted (thenRun enter run))
    refine ⟨c, widen all (by unfold globalTimeBound; rw [eq]; omega), halt, ?_⟩
    exact test.trans (GlobalRankEncoding.check_expand input witness)

theorem timeBound_exp {L w : Nat} (hw : w ≤ L * 2 ^ L) : timeBound L w ≤ 2 ^ (10 * L + 29) := by
  let B := 2 ^ (10 * L + 26)
  have lh : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have pCube : (L + 1) ^ 3 ≤ 2 ^ (3 * L) := by
    rw [Nat.mul_comm 3 L, pow_mul]
    exact Nat.pow_le_pow_left lh _
  have loaderCompiler : 3 * L + 3 + 80 * (L + 1) ^ 3 + (2 * L + 3) + 4 ≤ 90 * (L + 1) ^ 3 := by
    nlinarith only [Nat.zero_le L, Nat.zero_le (L ^ 2), Nat.zero_le (L ^ 3)]
  have fixed : 90 * (L + 1) ^ 3 ≤ B := calc
    _ ≤ 2 ^ 7 * 2 ^ (3 * L) := Nat.mul_le_mul (by decide) pCube
    _ = 2 ^ (7 + 3 * L) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have guard : RankWitnessLengthTM.timeBound L L w ≤ B :=
    (RankWitnessLengthTM.witness_clock_exp le_rfl le_rfl hw).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have rows : 2 ^ (7 * L + 18) ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
  have pairs : 2 ^ (4 * L + 7) ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
  have result : timeBound L w ≤ B * 8 := by
    unfold timeBound verificationTime
    change 3 * L + 3 + (80 * (L + 1) ^ 3 + (2 * L + 3) + RankWitnessLengthTM.timeBound L L w +
      2 ^ (7 * L + 18) + 2 ^ (4 * L + 7) + B + 4) ≤ B * 8
    omega
  calc
    _ ≤ B * 8 := result
    _ = _ := by rw [show 10 * L + 29 = (10 * L + 26) + 3 by omega, pow_add]; rfl

private theorem verificationTime_mono {a b w : Nat} (h : a ≤ b) : verificationTime a w ≤ verificationTime b w := by
  have cube : (a + 1) ^ 3 ≤ (b + 1) ^ 3 := Nat.pow_le_pow_left (by omega) _
  have guard := guard_clock (w := w) h h
  have rows : 2 ^ (7 * a + 18) ≤ 2 ^ (7 * b + 18) := Nat.pow_le_pow_right (by decide) (by omega)
  have pairs : 2 ^ (4 * a + 7) ≤ 2 ^ (4 * b + 7) := Nat.pow_le_pow_right (by decide) (by omega)
  have signs : 2 ^ (10 * a + 26) ≤ 2 ^ (10 * b + 26) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold verificationTime
  omega

theorem globalTimeBound_exp {L E w : Nat} (length : E ≤ GlobalRankEncoding.lengthBound L)
    (size : w ≤ GlobalRankEncoding.lengthBound L * 2 ^ GlobalRankEncoding.lengthBound L) :
    globalTimeBound L E w ≤ 2 ^ (50 * L + 30) := by
  let M := GlobalRankEncoding.lengthBound L
  have verification : verificationTime E w ≤ 2 ^ (10 * M + 29) := calc
    _ ≤ verificationTime M w := verificationTime_mono length
    _ ≤ timeBound M w := by unfold timeBound; omega
    _ ≤ _ := timeBound_exp size
  have loader : 3 * L + 3 + GlobalRankExpandTM.timeBound L + (L + 2) ≤ 40 * (L + 1) ^ 2 := by
    unfold GlobalRankExpandTM.timeBound
    nlinarith only [Nat.zero_le L, Nat.zero_le (L ^ 2)]
  have square : (L + 1) ^ 2 ≤ 2 ^ (2 * L) := by
    rw [Nat.mul_comm 2 L, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self _
  have expansion : 40 * (L + 1) ^ 2 ≤ 2 ^ (10 * M + 29) := calc
    _ ≤ 2 ^ 6 * 2 ^ (2 * L) := Nat.mul_le_mul (by decide) square
    _ = 2 ^ (6 + 2 * L) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold M GlobalRankEncoding.lengthBound; omega)
  calc
    globalTimeBound L E w ≤ 2 ^ (10 * M + 29) * 2 := by unfold globalTimeBound; omega
    _ = _ := by
      rw [show 50 * L + 30 = (10 * M + 29) + 1 by unfold M GlobalRankEncoding.lengthBound; omega]
      exact (pow_succ (2 : Nat) (10 * M + 29)).symm

/-- The original actual-rank language has bounded certificates checked by
one finite machine with a single-exponential clock in the instance length. -/
theorem language_witness (input : List Bool) :
    ActualRankEncoding.Language input ↔
      ∃ witness c, witness.length ≤ input.length * 2 ^ input.length ∧
        Nonempty (EvalsToInTime machine.step (initList machine (pack input witness)) (some c) (2 ^ (10 * input.length + 29))) ∧
        machine.step c = none ∧ accepted c = true := by
  rw [← ActualRankEncoding.checkEncoding_iff]
  constructor
  · rintro ⟨witness, size, h⟩
    obtain ⟨c, ⟨run⟩, halt, eq⟩ := run_verifier input witness
    exact ⟨witness, c, size, ⟨⟨run.toEvalsTo, run.steps_le_m.trans (timeBound_exp size)⟩⟩, halt, eq.trans h⟩
  · rintro ⟨witness, c, size, ⟨run⟩, halt, accept⟩
    obtain ⟨d, ⟨checked⟩, checkedHalt, eq⟩ := run_verifier input witness
    have same : c = d := by
      have h₁ : c ∈ StateTransition.eval machine.step (initList machine (pack input witness)) :=
        StateTransition.mem_eval.mpr ⟨reaches_of_evalsTo _ run.toEvalsTo, halt⟩
      have h₂ : d ∈ StateTransition.eval machine.step (initList machine (pack input witness)) :=
        StateTransition.mem_eval.mpr ⟨reaches_of_evalsTo _ checked.toEvalsTo, checkedHalt⟩
      exact Part.mem_unique h₁ h₂
    exact ⟨witness, size, eq.symm.trans (same ▸ accept)⟩

/-- A single-exponential certificate and clock in the unexpanded length. -/
theorem global_language_witness (input : List Bool) :
    GlobalRankEncoding.Language input ↔
      ∃ witness c, witness.length ≤ GlobalRankEncoding.lengthBound input.length *
          2 ^ GlobalRankEncoding.lengthBound input.length ∧
        Nonempty (EvalsToInTime globalMachine.step (initList globalMachine (pack input witness))
          (some c) (2 ^ (50 * input.length + 30))) ∧ globalMachine.step c = none ∧ accepted c = true := by
  rw [← GlobalRankEncoding.expand_correct]
  constructor
  · intro mem
    obtain ⟨witness, size, checks⟩ := (ActualRankEncoding.checkEncoding_iff _).mpr mem
    have length := GlobalRankEncoding.expand_length input
    have small := size.trans (Nat.mul_le_mul length (Nat.pow_le_pow_right (by decide) length))
    obtain ⟨c, ⟨run⟩, halt, eq⟩ := run_global_verifier input witness
    rw [GlobalRankEncoding.check_expand] at checks
    exact ⟨witness, c, small, ⟨⟨run.toEvalsTo, run.steps_le_m.trans (globalTimeBound_exp length small)⟩⟩,
      halt, eq.trans checks⟩
  · rintro ⟨witness, c, _, ⟨run⟩, halt, accept⟩
    obtain ⟨d, ⟨checked⟩, checkedHalt, eq⟩ := run_global_verifier input witness
    have h₁ : c ∈ StateTransition.eval globalMachine.step (initList globalMachine (pack input witness)) :=
      StateTransition.mem_eval.mpr ⟨reaches_of_evalsTo _ run.toEvalsTo, halt⟩
    have h₂ : d ∈ StateTransition.eval globalMachine.step (initList globalMachine (pack input witness)) :=
      StateTransition.mem_eval.mpr ⟨reaches_of_evalsTo _ checked.toEvalsTo, checkedHalt⟩
    have same := Part.mem_unique h₁ h₂
    apply ActualRankEncoding.checkEncoding_sound (witness := witness)
    rw [GlobalRankEncoding.check_expand, ← eq, ← same]
    exact accept

end NPOracle.RankVerifierTM
