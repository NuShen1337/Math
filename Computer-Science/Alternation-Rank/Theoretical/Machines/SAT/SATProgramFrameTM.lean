import Theoretical.Machines.SAT.SATProgramFrameTMModel
import Theoretical.Machines.SAT.SATProgramRank
import Theoretical.Rank.EncodingConsumption

namespace NPOracle.SATProgramFrameTM

open Turing StateTransition ThresholdEncoding SATQueryCertificate
open SATQueryCertificate.ProgramRank (encodeProgram readProgram)

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (a b : Cfg) (k : Nat) : Prop := Nonempty (EvalsToInTime step a (some b) k)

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

private def saved (take : Bool) (word : List Bool) : List Bool :=
  if take then word.reverse else []

private def target (take : Bool) : Label := if take then .history else .choose

local macro "frame_step" : tactic =>
  `(tactic| simp [step,TM2.step,TM2.stepAux,instructions,ready,configuration,jump,emit,reject,saved,target,
    Function.update] <;> congr <;> funext k <;> cases k <;> rfl)

private theorem repeat_cons {A : Type} (n : Nat) (a : A) (tail : List A) :
    List.replicate n a ++ a :: tail = a :: (List.replicate n a ++ tail) := by
  rw [← show [a] ++ tail = a :: tail from rfl, ← List.append_assoc, ← List.replicate_succ',
    List.replicate_succ, List.cons_append]

private theorem choose_skip (s : Tapes) :
    step (ready .choose { s with index := ()::s.index }) = some (ready (.length false) s) := by frame_step
private theorem choose_take (s : Tapes) :
    step (ready .choose { s with index := [] }) = some (ready (.length true) { s with index := [] }) := by frame_step

private theorem length_bit (capture : Bool) (s : Tapes) :
    step (ready (.length capture) { s with source := true::s.source }) =
      some (ready (.length capture) { s with
        count := ()::s.count
        backward := saved capture [true] ++ s.backward }) := by
  cases capture <;> frame_step

private theorem length_end (capture : Bool) (s : Tapes) :
    step (ready (.length capture) { s with source := false::s.source }) =
      some (ready (.program capture) { s with backward := saved capture [false] ++ s.backward }) := by
  cases capture <;> frame_step

private theorem length_run (capture : Bool) (n : Nat) (s : Tapes) :
    RunsIn (ready (.length capture) { s with source := unary n ++ s.source })
      (ready (.program capture) { s with
        count := List.replicate n () ++ s.count
        backward := saved capture (unary n) ++ s.backward }) (n+1) := by
  induction n generalizing s with
  | zero => exact one (length_end capture s)
  | succ n ih =>
    have input : unary (n+1) = true :: unary n := by simp [unary,List.replicate_succ]
    have first := one (length_bit capture { s with source := unary n ++ s.source })
    have rest := ih { s with count := ()::s.count, backward := saved capture [true] ++ s.backward }
    cases capture <;> simpa only [input,saved,Bool.false_eq_true,ite_false,ite_true,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.singleton_append,List.append_assoc,List.replicate_succ,List.cons_append,
      repeat_cons,Nat.add_comm 1 (n+1)] using follow first rest

private theorem program_bit (capture b : Bool) (s : Tapes) :
    step (ready (.program capture) { s with source := b::s.source, count := ()::s.count }) =
      some (ready (.program capture) { s with backward := saved capture [b] ++ s.backward }) := by
  cases capture <;> cases b <;> frame_step

private theorem program_end (capture : Bool) (s : Tapes) :
    step (ready (.program capture) { s with count := [] }) = some (ready (target capture) { s with count := [] }) := by
  cases capture <;> frame_step

private theorem program_run (capture : Bool) (program : List Bool) (s : Tapes) :
    RunsIn (ready (.program capture) { s with source := program ++ s.source, count := List.replicate program.length () })
      (ready (target capture) { s with count := [], backward := saved capture program ++ s.backward })
      (program.length+1) := by
  induction program generalizing s with
  | nil => cases capture <;> exact one (program_end _ s)
  | cons b program ih =>
    have first := one (program_bit capture b { s with source := program ++ s.source, count := List.replicate program.length () })
    have rest := ih { s with backward := saved capture [b] ++ s.backward }
    cases capture <;> simpa only [saved,Bool.false_eq_true,ite_false,ite_true,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.append_assoc,List.replicate_succ,List.length_cons,List.cons_append,
      Nat.add_comm 1 (program.length+1)] using follow first rest

private theorem history_bit (b : Bool) (s : Tapes) :
    step (ready .history { s with history := b::s.history }) =
      some (ready .history { s with backward := b::s.backward }) := by
  cases b <;> frame_step

private theorem history_end (s : Tapes) :
    step (ready .history { s with history := [] }) = some (ready .reverse { s with history := [] }) := by frame_step

private theorem history_run (bits : List Bool) (s : Tapes) :
    RunsIn (ready .history { s with history := bits })
      (ready .reverse { s with history := [], backward := bits.reverse ++ s.backward }) (bits.length+1) := by
  induction bits generalizing s with
  | nil => exact one (history_end s)
  | cons b bits ih =>
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,Nat.add_comm 1 (bits.length+1)] using
      follow (one (history_bit b { s with history := bits })) (ih { s with backward := b::s.backward })

private theorem reverse_bit (b : Bool) (s : Tapes) :
    step (ready .reverse { s with backward := b::s.backward }) =
      some (ready .reverse { s with output := b::s.output }) := by
  cases b <;> frame_step

private theorem reverse_end (s : Tapes) :
    step (ready .reverse { s with backward := [] }) =
      some (configuration none { okay := true } { s with backward := [] }) := by frame_step

private theorem reverse_run (bits : List Bool) (s : Tapes) :
    RunsIn (ready .reverse { s with backward := bits })
      (configuration none { okay := true } { s with backward := [], output := bits.reverse ++ s.output })
        (bits.length+1) := by
  induction bits generalizing s with
  | nil => exact one (reverse_end s)
  | cons b bits ih =>
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,Nat.add_comm 1 (bits.length+1)] using
      follow (one (reverse_bit b { s with backward := bits })) (ih { s with output := b::s.output })

private theorem skip_field (program suffix : List Bool) (s : Tapes) :
    RunsIn (ready .choose { s with source := encodeProgram program ++ suffix, count := [], index := ()::s.index })
      (ready .choose { s with source := suffix, count := [] }) (2*program.length+3) := by
  let inside := { s with source := program ++ suffix, count := [] }
  have choose := one (choose_skip { inside with source := unary program.length ++ (program ++ suffix) })
  have len := length_run false program.length inside
  have chars := program_run false program { s with source := suffix }
  simp only [inside,saved,Bool.false_eq_true,ite_false,List.nil_append,List.append_nil,target] at len chars
  have run := follow choose (follow len chars)
  have clock : 1+(program.length+1+(program.length+1)) = 2*program.length+3 := by omega
  simpa only [inside,encodeProgram,List.append_assoc,clock] using run

private theorem skip_fields (prior : List (List Bool)) (tail : List Bool) (s : Tapes) :
    RunsIn (ready .choose { s with
      source := prior.flatMap encodeProgram ++ tail
      count := []
      index := List.replicate prior.length () ++ s.index })
      (ready .choose { s with source := tail, count := [] }) (3*(prior.flatMap encodeProgram).length) := by
  induction prior with
  | nil => exact ⟨EvalsToInTime.refl step _⟩
  | cons head prior ih =>
    have first := skip_field head (prior.flatMap encodeProgram ++ tail)
      { s with index := List.replicate prior.length () ++ s.index }
    have run := follow first ih
    have bound : 2*head.length+3+3*(prior.flatMap encodeProgram).length ≤
        3*((head::prior).flatMap encodeProgram).length := by
      simp only [List.flatMap_cons,List.length_append,encodeProgram,unary_length]
      omega
    simpa only [List.length_cons,List.flatMap_cons,List.replicate_succ,List.cons_append,List.append_assoc] using widen run bound

private theorem take_field (program suffix history : List Bool) :
    RunsIn (start (encodeProgram program ++ suffix) history 0) (final suffix (frame program history))
      (2*(frame program history).length+4) := by
  let a := (unary program.length).reverse
  let b := program.reverse ++ a
  let c := history.reverse ++ b
  have choose := one (choose_take { source := unary program.length ++ (program ++ suffix), history := history })
  have len := length_run true program.length { source := program ++ suffix, history := history }
  have chars := program_run true program { source := suffix, history := history, backward := a }
  have hist := history_run history { source := suffix, backward := b }
  have emit := reverse_run c { source := suffix }
  simp only [saved,ite_true,List.append_nil,target] at len chars emit
  have run := follow choose (follow len (follow chars (follow hist emit)))
  have text : c = (frame program history).reverse := by simp only [a,b,c,frame,List.reverse_append,List.append_assoc]
  have clock : 1+(program.length+1+(program.length+1+(history.length+1+(c.length+1)))) =
      2*(frame program history).length+4 := by
    rw [text,List.length_reverse]
    simp only [frame,List.length_append,unary_length]
    omega
  rw [clock,text,List.reverse_reverse] at run
  simpa only [start,final,encodeProgram,List.replicate_zero,List.append_assoc] using run

theorem run_selected_fields (prior : List (List Bool)) (program suffix history : List Bool) :
    let raw := prior.flatMap encodeProgram ++ encodeProgram program ++ suffix
    Nonempty (EvalsToInTime machine.step (start raw history prior.length)
      (some (final suffix (frame program history))) (timeBound raw history)) := by
  have skip := skip_fields prior (encodeProgram program ++ suffix) { history := history }
  simp only [List.append_nil] at skip
  have take := take_field program suffix history
  have run := follow skip take
  have bound : 3*(prior.flatMap encodeProgram).length + (2*(frame program history).length+4) ≤
      timeBound (prior.flatMap encodeProgram ++ encodeProgram program ++ suffix) history := by
    simp only [timeBound,encodeProgram,frame,List.length_append,unary_length]
    omega
  change RunsIn (start _ history prior.length) (final suffix (frame program history)) _
  simpa only [start,List.append_assoc] using widen run bound

private theorem program_prefix {raw program suffix : List Bool} (parsed : readProgram raw = some (program,suffix)) :
    raw = encodeProgram program ++ suffix := by
  unfold readProgram at parsed
  cases h : readUnary raw with
  | none => simp [h] at parsed
  | some pair =>
    obtain ⟨n,rest⟩ := pair
    by_cases enough : n ≤ rest.length
    · simp [h,enough] at parsed
      obtain ⟨rfl,rfl⟩ := parsed
      have len : (rest.take n).length = n := by simp [List.length_take,min_eq_left enough]
      rw [readUnary_prefix h,encodeProgram,len,List.append_assoc,List.take_append_drop]
    · simp [h,enough] at parsed

private theorem select_prefix {i : Nat} {raw program suffix : List Bool} (parsed : select i raw = some (program,suffix)) :
    ∃ prior : List (List Bool), prior.length = i ∧ raw = prior.flatMap encodeProgram ++ encodeProgram program ++ suffix := by
  induction i generalizing raw with
  | zero => exact ⟨[],rfl,program_prefix parsed⟩
  | succ i ih =>
    cases h : readProgram raw with
    | none => simp [select,h] at parsed
    | some pair =>
      obtain ⟨head,rest⟩ := pair
      have later : select i rest = some (program,suffix) := by simpa [select,h] using parsed
      obtain ⟨prior,len,same⟩ := ih later
      refine ⟨head::prior,by simp [len],?_⟩
      simp only [program_prefix h,same,List.flatMap_cons,List.append_assoc]

/-- Locate a program by index in the raw length-delimited field stream,
preserve the suffix, and append the current history exactly once. -/
theorem run_selected (i : Nat) (raw program suffix history : List Bool) (parsed : select i raw = some (program,suffix)) :
    Nonempty (EvalsToInTime machine.step (start raw history i)
      (some (final suffix (frame program history))) (timeBound raw history)) := by
  obtain ⟨prior,width,shape⟩ := select_prefix parsed
  rw [shape,← width]
  exact run_selected_fields prior program suffix history

/-- Selection agrees with the indexed program in the original dependent
decoder, even though the machine consumes a raw stream of fields. -/
theorem select_decoded_field {n : Nat} {raw suffix : List Bool} {program : Fin n → List Bool}
    (parsed : ActualRankEncoding.readFields (fun _ : Fin n => readProgram) raw = some (program,suffix))
    (i : Fin n) : ∃ rest, select i.val raw = some (program i,rest) := by
  induction n generalizing raw suffix with
  | zero => exact i.elim0
  | succ n ih =>
    cases first : readProgram raw with
    | none => simp [ActualRankEncoding.readFields,first] at parsed
    | some pair =>
      obtain ⟨head,rest⟩ := pair
      cases later : ActualRankEncoding.readFields (fun _ : Fin n => readProgram) rest with
      | none => simp [ActualRankEncoding.readFields,first,later] at parsed
      | some pair =>
        obtain ⟨laterPrograms,laterSuffix⟩ := pair
        simp [ActualRankEncoding.readFields,first,later] at parsed
        obtain ⟨rfl,rfl⟩ := parsed
        refine Fin.cases ?_ (fun j => ?_) i
        · exact ⟨rest,first⟩
        · obtain ⟨tail,same⟩ := ih later j
          exact ⟨tail,by simp [select,first,same]⟩

private theorem syntax_reject (capture : Bool) (s : Tapes) :
    step (ready (.length capture) { s with source := [] }) =
      some (configuration none {} { s with source := [] }) := by
  cases capture <;> frame_step

private theorem short_reject (capture : Bool) (s : Tapes) :
    step (ready (.program capture) { s with source := [], count := ()::s.count }) =
      some (configuration none {} { s with source := [] }) := by
  cases capture <;> frame_step

private abbrev Rejects (a : Cfg) (time : Nat) (old : List Bool) : Prop :=
  ∃ c, RunsIn a c time ∧ c.l = none ∧ c.var.okay = false ∧ c.stk .output = old

private theorem no_length (capture : Bool) (raw : List Bool) (s : Tapes) (h : readUnary raw = none) :
    Rejects (ready (.length capture) { s with source := raw }) (raw.length+1) s.output := by
  induction raw generalizing s with
  | nil => exact ⟨_,one (syntax_reject capture s),rfl,rfl,rfl⟩
  | cons b raw ih =>
    cases b with
    | false => cases h
    | true =>
      have inside : readUnary raw = none := by
        cases parsed : readUnary raw with
        | none => rfl
        | some pair => simp [readUnary,parsed] at h
      have first := one (length_bit capture { s with source := raw })
      obtain ⟨c,rest,stop,invalid,result⟩ := ih
        { s with count := ()::s.count, backward := saved capture [true] ++ s.backward } inside
      exact ⟨c,by simpa only [List.length_cons,Nat.add_comm 1 (raw.length+1)] using follow first rest,
        stop,invalid,result⟩

private theorem short_body (capture : Bool) (raw : List Bool) (n : Nat) (s : Tapes) (h : raw.length < n) :
    Rejects (ready (.program capture) { s with source := raw, count := List.replicate n () })
      (raw.length+1) s.output := by
  induction raw generalizing n s with
  | nil =>
    cases n with
    | zero => cases h
    | succ n => exact ⟨_,one (short_reject capture { s with count := List.replicate n () }),rfl,rfl,rfl⟩
  | cons b raw ih =>
    cases n with
    | zero => cases h
    | succ n =>
      have first := one (program_bit capture b { s with source := raw, count := List.replicate n () })
      obtain ⟨c,rest,stop,invalid,result⟩ := ih n { s with backward := saved capture [b] ++ s.backward }
        (by simp only [List.length_cons] at h; omega)
      exact ⟨c,by simpa only [List.length_cons,List.replicate_succ,Nat.add_comm 1 (raw.length+1)] using follow first rest,
        stop,invalid,result⟩

private theorem bad_field (capture : Bool) (raw : List Bool) (s : Tapes) (h : readProgram raw = none) :
    Rejects (ready (.length capture) { s with source := raw, count := [] }) (raw.length+1) s.output := by
  cases parsed : readUnary raw with
  | none => exact no_length capture raw { s with count := [] } parsed
  | some pair =>
    obtain ⟨n,body⟩ := pair
    have short : body.length < n := by
      by_contra! enough
      simp [readProgram,parsed,enough] at h
    have len := length_run capture n { s with source := body, count := [] }
    have shape := readUnary_prefix parsed
    simp only [List.append_nil] at len
    obtain ⟨c,run,halt,invalid,result⟩ := short_body capture body n
      { s with backward := saved capture (unary n) ++ s.backward } short
    have both := follow len run
    have clock : n+1+(body.length+1) = raw.length+1 := by simp only [readUnary_length parsed,Nat.add_assoc]
    rw [← shape,clock] at both
    exact ⟨c,both,halt,invalid,result⟩

private theorem missing_field (i : Nat) (raw history : List Bool) (h : select i raw = none) :
    Rejects (start raw history i) (3*raw.length+2) [] := by
  induction i generalizing raw with
  | zero =>
    have first := one (choose_take { source := raw, history := history })
    obtain ⟨c,run,stop,invalid,result⟩ := bad_field true raw { history := history } h
    exact ⟨c,widen (follow first run) (by omega),stop,invalid,result⟩
  | succ i ih =>
    cases parsed : readProgram raw with
    | none =>
      have first := one (choose_skip { source := raw, history := history, index := List.replicate i () })
      obtain ⟨c,run,stop,invalid,result⟩ := bad_field false raw
        { history := history, index := List.replicate i () } parsed
      exact ⟨c,widen (follow first run) (by omega),stop,invalid,result⟩
    | some pair =>
      obtain ⟨program,suffix⟩ := pair
      have later : select i suffix = none := by simpa [select,parsed] using h
      obtain ⟨c,rest,stop,invalid,result⟩ := ih suffix later
      have first := skip_field program suffix { history := history, index := List.replicate i () }
      have shape := program_prefix parsed
      have clock : 2*program.length+3+(3*suffix.length+2) ≤ 3*raw.length+2 := by
        rw [shape]
        simp only [encodeProgram,List.length_append,unary_length]
        omega
      have run := widen (follow first rest) clock
      rw [← shape] at run
      exact ⟨c,run,stop,invalid,result⟩

/-- A missing selected field, a malformed unary length, or a truncated
skipped or selected field rejects before any generator is started. -/
theorem run_missing_selection (i : Nat) (raw history : List Bool) (absent : select i raw = none) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start raw history i) (some c) (3*raw.length+2)) ∧
      c.l = none ∧ c.var.okay = false ∧ c.stk .output = [] :=
  missing_field i raw history absent

end NPOracle.SATProgramFrameTM
