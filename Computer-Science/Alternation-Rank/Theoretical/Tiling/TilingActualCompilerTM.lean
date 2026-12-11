import Theoretical.Tiling.TilingActualCompilerTMModel
import Theoretical.Tiling.TilingActualStart
import Theoretical.Tiling.TilingActualSuffixTM
import Theoretical.Tiling.TilingLastSignTM
import Theoretical.Rank.GlobalRankExpandTM
import Theoretical.Tiling.TilingCompilationCertificate

namespace NPOracle.GridTiling.TilingActualCompilerTM

open Turing StateTransition ThresholdEncoding

noncomputable section

set_option maxRecDepth 4096

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (a b : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step a (some b) n)

private theorem one {a b : Cfg} (h : step a = some b) : RunsIn a b 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩
private theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (g : RunsIn b c n) :
    RunsIn a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step m n a b (some c) h g⟩
private theorem widen {a b : Cfg} {m n : Nat} (h : RunsIn a b m) (le : m ≤ n) :
    RunsIn a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

private def blank : Tapes := fun _ => []

private theorem prepared_injective : Function.Injective preparedPhase.slot := by
  intro x y h
  cases h
  rfl
private theorem suffix_injective : Function.Injective suffixPhase.slot := by
  intro x y h
  cases x <;> cases y <;> cases h <;> rfl
private theorem signs_injective : Function.Injective signsPhase.slot := by
  intro x y h
  cases x <;> cases y <;> cases h <;> rfl
private theorem global_injective : Function.Injective globalPhase.slot := by
  intro x y h
  cases h
  rfl

private theorem initial (raw : List Bool) :
    StackPhaseLink.image preparedPhase blank (initList TilingActualStart.machine raw) = initList machine raw := by
  have h := StackPhaseLink.place_agrees preparedPhase prepared_injective blank (initList machine raw).stk
    (initList TilingActualStart.machine raw).stk (fun k => by
      cases k with
      | seed s =>
        cases s with
        | raw r =>
          cases r with
          | parse p =>
            cases p with
            | header t => cases t <;> rfl
            | _ => rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl)
    (fun k missing => by
      cases k with
      | prepared p => exact False.elim (missing ⟨p,rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def preparedTapes (c : TilingCompilationTM.Cfg) : Tapes :=
  StackPhaseLink.place preparedPhase blank c.stk

private theorem prepared_at (c : TilingCompilationTM.Cfg) (k : TilingCompilationTM.Stack) :
    preparedTapes c (.prepared k) = c.stk k :=
  StackPhaseLink.place_here preparedPhase prepared_injective _ _ k

private theorem prepared_other (c : TilingCompilationTM.Cfg) (k : Stack)
    (missing : ¬ ∃ t, Stack.prepared t = k) : preparedTapes c k = [] :=
  StackPhaseLink.place_other preparedPhase _ _ k missing

private theorem enter_suffix (c : TilingCompilationTM.Cfg) (entry : c.l = some .enterOutput)
    (n : Nat) (form th : List Bool)
    (count : c.stk (.role .queries) = List.replicate n ())
    (formula : c.stk (.frame .output) = form)
    (threshold : c.stk (.seed (.raw (.arithmetic .threshold))) = th) :
    RunsIn (StackPhaseLink.image preparedPhase blank c)
      (StackPhaseLink.image suffixPhase (preparedTapes c) (TilingActualSuffixTM.start n form th)) 2 := by
  let after : Cfg := ⟨some .afterPrep,.prepared (.sign TilingSignTM.clear),preparedTapes c⟩
  have halt : step (StackPhaseLink.image preparedPhase blank c) = some after := by
    unfold StackPhaseLink.image
    rw [entry]
    rfl
  have tape := StackPhaseLink.place_agrees suffixPhase suffix_injective (preparedTapes c) (preparedTapes c)
    (TilingActualSuffixTM.start n form th).stk (fun k => by
      cases k with
      | arity => exact (prepared_at c _).trans count
      | formula => exact (prepared_at c _).trans formula
      | threshold => exact (prepared_at c _).trans threshold
      | projection | retained | backward | output =>
        exact prepared_other c _ (by rintro ⟨t,e⟩; cases e))
    (fun _ _ => rfl)
  have next : step after = some (StackPhaseLink.image suffixPhase (preparedTapes c) (TilingActualSuffixTM.start n form th)) := by
    unfold StackPhaseLink.image
    rw [tape]
    rfl
  exact follow (one halt) (one next)

private def suffixTapes (c : TilingCompilationTM.Cfg) (q : Nat) (formula threshold : List Bool) : Tapes :=
  StackPhaseLink.place suffixPhase (preparedTapes c) (TilingActualSuffixTM.final q formula threshold).stk

private theorem suffix_at (c : TilingCompilationTM.Cfg) (q : Nat) (formula threshold : List Bool)
    (k : TilingActualSuffixTM.Stack) :
    suffixTapes c q formula threshold (suffixPhase.slot k) =
      StackPhaseLink.encodeTape suffixPhase k ((TilingActualSuffixTM.final q formula threshold).stk k) :=
  StackPhaseLink.place_here suffixPhase suffix_injective _ _ k

private theorem suffix_other (c : TilingCompilationTM.Cfg) (q : Nat) (formula threshold : List Bool)
    (k : Stack) (missing : ¬ ∃ t, suffixPhase.slot t = k) :
    suffixTapes c q formula threshold k = preparedTapes c k :=
  StackPhaseLink.place_other suffixPhase _ _ k missing

private def headerTapes (s : Tapes) (retained width pending : List Unit) (backward : List Bool) : Tapes
  | .suffix .retained => retained
  | .signs .width => width
  | .global .remaining => pending
  | .global .backward => backward
  | k => s k

private def copyCfg (s : Tapes) (retained width pending : List Unit) (backward : List Bool) : Cfg :=
  ⟨some .copyHeader,.suffix none,headerTapes s retained width pending backward⟩

private def headerFinal (s : Tapes) (width pending : List Unit) (backward : List Bool) : Cfg :=
  ⟨some (.signs .count),.signs none,headerTapes s [] width pending backward⟩

local macro "header_step" : tactic =>
  `(tactic| simp [step,TM2.step,TM2.stepAux,instructions,headerUnit,copyCfg,headerFinal,headerTapes,
    Function.update] <;> congr <;> funext k <;> cases k <;> rename_i t <;> cases t <;> rfl)

private theorem copy_bit (s : Tapes) (rest width pending : List Unit) (out : List Bool) :
    step (copyCfg s (() :: rest) width pending out) =
      some (copyCfg s rest (() :: width) (() :: pending) (true :: out)) := by
  header_step

private theorem copy_end (s : Tapes) (width pending : List Unit) (out : List Bool) :
    step (copyCfg s [] width pending out) = some (headerFinal s width pending (false :: true :: out)) := by
  header_step

private theorem repeat_cons {A : Type} (n : Nat) (a : A) (tail : List A) :
    List.replicate n a ++ a :: tail = a :: (List.replicate n a ++ tail) := by
  rw [← show [a] ++ tail = a :: tail from rfl, ← List.append_assoc, ← List.replicate_succ',
    List.replicate_succ, List.cons_append]

private theorem copy_run (s : Tapes) (n : Nat) (width pending : List Unit) (out : List Bool) :
    RunsIn (copyCfg s (List.replicate n ()) width pending out)
      (headerFinal s (List.replicate n () ++ width) (List.replicate n () ++ pending)
        ((unary (n+1)).reverse ++ out)) (n+1) := by
  induction n generalizing width pending out with
  | zero => exact one (copy_end s width pending out)
  | succ n ih =>
    have header (m : Nat) : (unary (m+1)).reverse = false :: true :: List.replicate m true := by
      simp only [unary,List.reverse_append,List.reverse_replicate,show [false].reverse = [false] from rfl,
        List.singleton_append]
      rw [List.replicate_succ]
    simpa only [header, List.replicate_succ, List.cons_append, repeat_cons, Nat.add_comm 1 (n+1)] using
      follow (one (copy_bit s (List.replicate n ()) width pending out)) (ih (() :: width) (() :: pending) (true :: out))

private def signStart (q : Nat) (signs : List Bool) : TilingLastSignTM.Cfg :=
  TilingLastSignTM.ready .count { width := List.replicate q (), source := signs, reverse := (unary (q+1)).reverse }

private def signDone (q : Nat) (signs : List Bool) : TilingLastSignTM.Cfg :=
  TilingLastSignTM.config none {
    width := List.replicate q ()
    reverse := (TilingActualFields.signs q signs).reverse ++ (unary (q+1)).reverse }

private def afterHeader (s : Tapes) (q : Nat) : Tapes :=
  headerTapes s [] (List.replicate q ()) (List.replicate q ()) (unary (q+1)).reverse

private theorem before_signs (c : TilingCompilationTM.Cfg) (q : Nat) (signs formula threshold : List Bool)
    (signWord : c.stk (.sign .output) = signs) :
    RunsIn (StackPhaseLink.image suffixPhase (preparedTapes c) (TilingActualSuffixTM.final q formula threshold))
      (StackPhaseLink.image signsPhase (afterHeader (suffixTapes c q formula threshold) q) (signStart q signs)) (q+1) := by
  let s := suffixTapes c q formula threshold
  have empty (k : Stack) (src : ¬ ∃ t, Stack.prepared t = k) (comes : ¬ ∃ t, suffixPhase.slot t = k) :
      s k = [] :=
    (suffix_other c q formula threshold k comes).trans (prepared_other c k src)
  have width : s (.signs .width) = [] := empty _ (by rintro ⟨t,e⟩; cases e)
    (by rintro ⟨t,e⟩; cases t <;> cases e)
  have pending : s (.global .remaining) = [] := empty _ (by rintro ⟨t,e⟩; cases e)
    (by rintro ⟨t,e⟩; cases t <;> cases e)
  have back : s (.global .backward) = [] := empty _ (by rintro ⟨t,e⟩; cases e)
    (by rintro ⟨t,e⟩; cases t <;> cases e)
  have count : s (.suffix .retained) = List.replicate q () := suffix_at c q formula threshold .retained
  have first : headerTapes s (List.replicate q ()) [] [] [] = s := by
    funext k
    cases k with
    | prepared k => rfl
    | suffix k => cases k <;> first | rfl | exact count.symm
    | signs k => cases k <;> first | rfl | exact width.symm
    | global k => cases k <;> first | rfl | exact pending.symm | exact back.symm
  have readySign : StackPhaseLink.place signsPhase (afterHeader s q) (signStart q signs).stk = afterHeader s q := by
    apply StackPhaseLink.place_agrees signsPhase signs_injective
    · intro k
      cases k with
      | width | reverse => rfl
      | source =>
        exact (suffix_other c q formula threshold (.prepared (.sign .output))
          (by rintro ⟨t,e⟩; cases t <;> cases e)).trans ((prepared_at c _).trans signWord)
      | left | right | scratch =>
        all_goals
          exact empty _ (by rintro ⟨t,e⟩; cases e) (by rintro ⟨t,e⟩; cases t <;> cases e)
    · intro _ _
      rfl
  have boot : copyCfg s (List.replicate q ()) [] [] [] =
      StackPhaseLink.image suffixPhase (preparedTapes c) (TilingActualSuffixTM.final q formula threshold) := by
    change (⟨some .copyHeader,.suffix none,headerTapes s (List.replicate q ()) [] [] []⟩ : Cfg) =
      ⟨some .copyHeader,.suffix none,s⟩
    rw [first]
  have beginSigns : headerFinal s (List.replicate q ()) (List.replicate q ()) (unary (q+1)).reverse =
      StackPhaseLink.image signsPhase (afterHeader s q) (signStart q signs) := by
    unfold StackPhaseLink.image
    rw [readySign]
    rfl
  have run := copy_run s q [] [] []
  simp only [List.append_nil] at run
  rw [boot,beginSigns] at run
  exact run

private def localWork (q : Nat) (signs : List Bool) : GlobalRankExpandTM.Work :=
  {
    remaining := List.replicate q ()
    backward := (TilingActualFields.signs q signs).reverse ++ (unary (q+1)).reverse }

private def sourceHeader (q : Nat) (formula threshold : List Bool) : RankHeaderTM.Stacks :=
  { source := TilingActualSuffixTM.suffix q formula threshold }

private def signTapes (c : TilingCompilationTM.Cfg) (q : Nat) (signs formula threshold : List Bool) : Tapes :=
  StackPhaseLink.place signsPhase (afterHeader (suffixTapes c q formula threshold) q) (signDone q signs).stk

private theorem enter_locals (c : TilingCompilationTM.Cfg) (q : Nat) (signs formula threshold : List Bool) :
    step (StackPhaseLink.image signsPhase (afterHeader (suffixTapes c q formula threshold) q) (signDone q signs)) =
      some (StackPhaseLink.image globalPhase (signTapes c q signs formula threshold)
        (GlobalRankExpandTM.ready .nextLocal (localWork q signs) (sourceHeader q formula threshold))) := by
  let s := signTapes c q signs formula threshold
  have preserve (k : GlobalRankExpandTM.Stack) (h : k ≠ .backward) :
      s (.global k) = afterHeader (suffixTapes c q formula threshold) q (.global k) :=
    StackPhaseLink.place_other signsPhase _ _ _
      (by
        rintro ⟨t,e⟩
        cases t with
        | reverse => exact h (by cases e; rfl)
        | _ => cases e)
  have empty (k : GlobalRankExpandTM.Stack) (h : k ≠ .backward) (hk : k ≠ .header .source)
      (pending : k ≠ .remaining) : s (.global k) = [] := by
    have frozen : afterHeader (suffixTapes c q formula threshold) q (.global k) =
        suffixTapes c q formula threshold (.global k) := by
      cases k <;> first | rfl | exact False.elim (h rfl) | exact False.elim (pending rfl)
    refine (preserve k h).trans (frozen.trans ((suffix_other c q formula threshold (.global k) ?_).trans
      (prepared_other c _ (by rintro ⟨t,e⟩; cases e))))
    rintro ⟨t,e⟩
    cases t with
    | output => exact hk (by cases e; rfl)
    | _ => cases e
  have tape := StackPhaseLink.place_agrees globalPhase global_injective s s
    (GlobalRankExpandTM.ready .nextLocal (localWork q signs) (sourceHeader q formula threshold)).stk
    (fun k => by
      cases k with
      | remaining => exact preserve _ (by decide)
      | backward => exact StackPhaseLink.place_here signsPhase signs_injective _ _ .reverse
      | header j =>
        cases j with
        | source => exact (preserve _ (by decide)).trans (suffix_at c q formula threshold .output)
        | _ => exact empty _ (by decide) (by decide) (by decide)
      | _ => exact empty _ (by decide) (by decide) (by decide))
    (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [tape]
  rfl

private def writeFinal (work : GlobalRankExpandTM.Work) (header : RankHeaderTM.Stacks) (word : List Bool) :
    GlobalRankExpandTM.Cfg :=
  GlobalRankExpandTM.config none { GlobalRankExpandTM.clear with accepted := true } { work with backward := [] }
    (RankHeaderTM.ready .queries { header with source := word.reverse ++ header.source }).stk

private theorem write_run (work : GlobalRankExpandTM.Work) (header : RankHeaderTM.Stacks) (word : List Bool) :
    Nonempty (EvalsToInTime GlobalRankExpandTM.machine.step
      (GlobalRankExpandTM.ready .writeOut { work with backward := word } header)
      (some (writeFinal work header word)) (word.length+1)) := by
  let localStep := TM2.step GlobalRankExpandTM.instructions
  induction word generalizing header with
  | nil =>
    have h : localStep (GlobalRankExpandTM.ready .writeOut { work with backward := [] } header) =
        some (writeFinal work header []) := by
      simp [localStep,TM2.step,GlobalRankExpandTM.instructions,GlobalRankExpandTM.ready,GlobalRankExpandTM.config,
        GlobalRankExpandTM.stores,GlobalRankExpandTM.clear,writeFinal,TM2.stepAux,RankHeaderTM.ready,RankHeaderTM.config]
    exact ⟨⟨⟨1,h⟩,le_rfl⟩⟩
  | cons b rest ih =>
    let current := GlobalRankExpandTM.ready .writeOut { work with backward := b :: rest } header
    let nextHeader := { header with source := b :: header.source }
    let next := GlobalRankExpandTM.ready .writeOut { work with backward := rest } nextHeader
    have move : localStep current = some next := by
      simp [current,next,nextHeader,localStep,TM2.step,GlobalRankExpandTM.instructions,GlobalRankExpandTM.ready,
        GlobalRankExpandTM.config,GlobalRankExpandTM.stores,GlobalRankExpandTM.clear,GlobalRankExpandTM.jump,
        TM2.stepAux,RankHeaderTM.ready,RankHeaderTM.config]
      funext k
      cases k with | header j => cases j <;> rfl | _ => rfl
    have h : EvalsToInTime localStep current (some next) 1 := ⟨⟨1,move⟩,le_rfl⟩
    obtain ⟨restRun⟩ := ih nextHeader
    have all := EvalsToInTime.trans localStep 1 (rest.length+1) current next _ h restRun
    have same : writeFinal work nextHeader rest = writeFinal work header (b :: rest) := by
      simp only [writeFinal,nextHeader,List.reverse_cons,List.append_assoc,List.singleton_append]
    change EvalsToInTime localStep current (some (writeFinal work nextHeader rest)) _ at all
    rw [same] at all
    exact ⟨all⟩

private def localPrefix (q : Nat) (signs : List Bool) : List Bool :=
  unary (q+1) ++ TilingActualFields.signs q signs ++ GlobalRankEncoding.trueFields 0 q

private theorem emit_locals (c : TilingCompilationTM.Cfg) (q : Nat) (signs formula threshold : List Bool) :
    ∃ last : Cfg, RunsIn (StackPhaseLink.image globalPhase (signTapes c q signs formula threshold)
        (GlobalRankExpandTM.ready .nextLocal (localWork q signs) (sourceHeader q formula threshold))) last
        (q*(2*q+3)+1+((localPrefix q signs).length+1)+1) ∧
      last.l = none ∧ last.stk output = TilingActualFields.packed q signs formula threshold := by
  let frame := signTapes c q signs formula threshold
  let work := localWork q signs
  let hdr := sourceHeader q formula threshold
  let ws : GlobalRankExpandTM.Work := { arity := List.replicate q () }
  let prefixWord := localPrefix q signs
  let emitted := writeFinal ws hdr prefixWord.reverse
  have locals := GlobalRankExpandTM.locals_run work hdr 0 q q (by omega)
  have copy := write_run ws hdr prefixWord.reverse
  have localExact : (GlobalRankEncoding.trueFields 0 q).reverse ++ work.backward = prefixWord.reverse := by
    simp [work,localWork,prefixWord,localPrefix,List.reverse_append,List.append_assoc]
  simp only [List.replicate_zero, Nat.zero_add, localExact] at locals
  have first := StackPhaseLink.embed_run globalPhase global_injective (fun _ => rfl) frame
    GlobalRankExpandTM.instructions instructions (fun _ => rfl) locals
  have next := StackPhaseLink.embed_run globalPhase global_injective (fun _ => rfl) frame
    GlobalRankExpandTM.instructions instructions (fun _ => rfl) copy
  let last : Cfg := ⟨none,.global emitted.var,StackPhaseLink.place globalPhase frame emitted.stk⟩
  have stop : step (StackPhaseLink.image globalPhase frame emitted) = some last := rfl
  have run := follow (follow first next) (one stop)
  have out : last.stk output = emitted.stk (.header .source) :=
    StackPhaseLink.place_here globalPhase global_injective _ _ (.header .source)
  have packed : emitted.stk (.header .source) = TilingActualFields.packed q signs formula threshold := by
    simp [emitted,writeFinal,GlobalRankExpandTM.config,GlobalRankExpandTM.stores,RankHeaderTM.ready,RankHeaderTM.config,
      hdr,sourceHeader,prefixWord,localPrefix,TilingActualFields.packed,TilingActualSuffixTM.suffix,List.append_assoc]
  change RunsIn (StackPhaseLink.image globalPhase frame (GlobalRankExpandTM.ready .nextLocal work hdr)) last
      (q*(2*q+3)+1+(prefixWord.reverse.length+1)+1) at run
  rw [List.length_reverse] at run
  exact ⟨last,run,rfl,out.trans packed⟩

private theorem run_post (c : TilingCompilationTM.Cfg) (entry : c.l = some .enterOutput)
    (q : Nat) (signs formula threshold : List Bool)
    (count : c.stk (.role .queries) = List.replicate q ())
    (signWord : c.stk (.sign .output) = signs)
    (formulaWord : c.stk (.frame .output) = formula)
    (thresholdWord : c.stk (.seed (.raw (.arithmetic .threshold))) = threshold)
    (size : signs.length = 2*(q*q)) :
    ∃ last : Cfg, RunsIn (StackPhaseLink.image preparedPhase blank c) last
        (2+(TilingActualSuffixTM.timeBound q formula threshold+(q+1+(8*(q+1)^2+
          (1+(q*(2*q+3)+1+((localPrefix q signs).length+1)+1)))))) ∧
      last.l = none ∧ last.stk output = TilingActualFields.packed q signs formula threshold := by
  have start := enter_suffix c entry q formula threshold count formulaWord thresholdWord
  have emitSuffix := StackPhaseLink.embed_run suffixPhase suffix_injective (fun _ => rfl) (preparedTapes c)
    TilingActualSuffixTM.instructions instructions (fun _ => rfl) (TilingActualSuffixTM.run_suffix q formula threshold)
  have header := before_signs c q signs formula threshold signWord
  have appendSigns := StackPhaseLink.embed_run signsPhase signs_injective (fun _ => rfl)
    (afterHeader (suffixTapes c q formula threshold) q) TilingLastSignTM.instructions instructions (fun _ => rfl)
    (TilingLastSignTM.run_signs q signs (unary (q+1)).reverse size)
  have transition := one (enter_locals c q signs formula threshold)
  obtain ⟨last,write,stop,exactOutput⟩ := emit_locals c q signs formula threshold
  exact ⟨last,follow start (follow emitSuffix (follow header (follow appendSigns (follow transition write)))),
    stop,exactOutput⟩

private theorem numerical_clock (q f t p g : Nat)
    (parts : q*q+q+f+t ≤ g) (prefixBound : p ≤ q+2+2*(q+1)^2+q*(q+6)) :
    2 + (2*((1+1)+(q+1)+f+(0+1)+(q+1)+t)+1) + (q+1) + 8*(q+1)^2 +
      (1+(q*(2*q+3)+1)+(p+1)+1) ≤ 60*g+40 := by
  ring_nf at parts prefixBound ⊢
  omega

private theorem parts_fit (q f t g : Nat)
    (h : g = q+1+2*(q*q)+(1+1+(q+1)+f)+t) : q*q+q+f+t ≤ g := by omega

private theorem prefix_fit (q p f : Nat) (h : p = q+1+1+2*((q+1)*(q+1))+f)
    (bound : f ≤ q*(q+6)) : p ≤ q+2+2*(q+1)^2+q*(q+6) := by
  rw [pow_two]
  omega

private theorem post_clock {w d : Nat} (T : Instance w d) :
    let q := queryCount w d
    let signs := TilingSignWord.planes (TilingSignWord.roles w d)
    let formula := TilingFormulaEncoding.formula T
    let threshold := encodeNat (2*(T.side*T.side))
    2+(TilingActualSuffixTM.timeBound q formula threshold+(q+1+(8*(q+1)^2+
      (1+(q*(2*q+3)+1+((localPrefix q signs).length+1)+1))))) ≤ 60*(encodeGlobalTiling T).length+40 := by
  let q := queryCount w d
  let signs := TilingSignWord.planes (TilingSignWord.roles w d)
  let formula := TilingFormulaEncoding.formula T
  let threshold := encodeNat (2*(T.side*T.side))
  have total : (encodeGlobalTiling T).length = q+1+2*(q*q)+(1+1+(q+1)+formula.length)+threshold.length := by
    have h := congrArg List.length (TilingFormulaEncoding.encode_reduction_fields T)
    simpa only [TilingFormulaEncoding.circuit, TilingSignWord.planes_encode, encodeSigns_length,
      unary_length,List.length_append,Nat.add_assoc,q,formula,threshold] using h
  have prefixLen : (localPrefix q signs).length =
      q+1+1+2*((q+1)*(q+1))+(GlobalRankEncoding.trueFields 0 q).length := by
    simp only [localPrefix, signs, TilingSignWord.planes_encode, TilingActualFields.signs_encode,
      encodeSigns_length, unary_length,List.length_append,Nat.add_assoc]
  have fields : (GlobalRankEncoding.trueFields 0 q).length ≤ q*(q+6) := by
    simpa only [Nat.zero_add] using GlobalRankEncoding.trueFields_length 0 q
  have h := numerical_clock q formula.length threshold.length (localPrefix q signs).length
    (encodeGlobalTiling T).length (parts_fit _ _ _ _ total) (prefix_fit _ _ _ prefixLen fields)
  simpa only [TilingActualSuffixTM.timeBound,TilingActualSuffixTM.suffix,List.length_append,unary_length,
    Nat.add_assoc,q,signs,formula,threshold] using h

private theorem finish_clock (n base rows extra : Nat) (bound : extra ≤ 60*(2500*(n+1)^7)+40) :
    (base+rows+100000)*(n+1)^8+extra ≤ (base+rows+300000)*(n+1)^8 := by
  calc
    _ ≤ (base+rows+100000)*(n+1)^8+(60*(2500*(n+1)^7)+40) := Nat.add_le_add_left bound _
    _ ≤ _ := by ring_nf; omega

private theorem malformed_clock (n base rows : Nat) :
    (base+rows+100000)*(n+1)^8+1 ≤ (base+rows+300000)*(n+1)^8 := by ring_nf; omega

/-- The fixed-last-bit reduction computes the exact existing
`reduceTilingActual` wire format within a uniform degree-eight clock. -/
theorem run_actual_at (rate : Nat) (certified : TilingCompilationTM.TileClockCertificate rate) (raw : List Bool) :
    ∃ last : Cfg, Nonempty (EvalsToInTime machine.step (initList machine raw) (some last) (timeBound rate raw.length)) ∧
      machine.step last = none ∧ last.stk output = reduceTilingActual raw := by
  cases decode : readTilingInput raw with
  | none =>
    obtain ⟨c,prepare,hstop,p,reg⟩ := TilingActualStart.run_invalid raw decode rate
    have beginRun := StackPhaseLink.embed_run preparedPhase prepared_injective (fun _ => rfl) blank
      TilingActualStart.instructions instructions (fun _ => rfl) prepare
    rw [initial] at beginRun
    let last : Cfg := ⟨none,.prepared c.var,preparedTapes c⟩
    have reject : step (StackPhaseLink.image preparedPhase blank c) = some last := by
      unfold StackPhaseLink.image last
      rw [hstop,reg]
      rfl
    have out : last.stk output = [] := prepared_other c _ (by rintro ⟨t,e⟩; cases e)
    refine ⟨last,widen (follow beginRun (one reject)) ?_,rfl,?_⟩
    · exact malformed_clock raw.length TilingCompilationTM.seedCoefficient (TilingTileRowsTM.rowsClockCoefficient rate)
    · rw [out,reduceTilingActual,decode]
      rfl
  | some I =>
    obtain ⟨c,prepare,label,count,signs,formula,threshold⟩ := TilingActualStart.run_prepared rate certified decode
    have stage := StackPhaseLink.embed_run preparedPhase prepared_injective (fun _ => rfl) blank
      TilingActualStart.instructions instructions (fun _ => rfl) prepare
    rw [initial] at stage
    let q := queryCount I.side.size I.tiles
    let signWord := TilingSignWord.planes (TilingSignWord.roles I.side.size I.tiles)
    have full : signWord.length = 2*(q*q) := by simp [signWord,q,TilingSignWord.planes_encode,encodeSigns_length]
    obtain ⟨last,write,stop,out⟩ := run_post c label q signWord (TilingFormulaEncoding.formula I.grid)
      (encodeNat (2*(I.side*I.side))) count signs formula threshold full
    have exactBits : last.stk output = reduceTilingActual raw := by
      rw [out,reduceTilingActual,decode]
      exact TilingActualFields.packed_exact I.grid
    have size : (encodeGlobalTiling I.grid).length ≤ 2500*(raw.length+1)^7 := by
      simpa only [reduceTilingGlobal,decode] using global_output_length_polynomial raw
    refine ⟨last,widen (follow stage write) ?_,?_,exactBits⟩
    · exact finish_clock raw.length TilingCompilationTM.seedCoefficient (TilingTileRowsTM.rowsClockCoefficient rate)
        _ ((post_clock I.grid).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 60 size) 40))
    · obtain ⟨l,r,s⟩ := last
      cases l with | none => rfl | some l => cases stop

/-- A single finite machine realizes the fixed-last-bit reduction on every
raw bit string, with a common degree-eight polynomial bound. -/
theorem run_actual : ∃ rate : Nat, ∀ raw : List Bool,
    ∃ last : Cfg, Nonempty (EvalsToInTime machine.step (initList machine raw) (some last) (timeBound rate raw.length)) ∧
      machine.step last = none ∧ last.stk output = reduceTilingActual raw := by
  obtain ⟨rate,certified⟩ := TilingCompilationTM.tileClockExists
  exact ⟨rate,run_actual_at rate certified⟩

end

end NPOracle.GridTiling.TilingActualCompilerTM
