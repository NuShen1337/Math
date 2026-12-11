import Theoretical.Machines.SAT.SATProgramCertifyRowsTMModel
import Theoretical.Machines.SAT.SATProgramCertifyTranscriptTM

namespace NPOracle.SATProgramCertifyRowsTM

open Turing StateTransition SATQueryCertificate

noncomputable section

set_option maxRecDepth 4096

private abbrev step (G : Generator) := TM2.step (instructions G)
abbrev Runs (G : Generator) (a b : Cfg G) (n : Nat) := Nonempty (EvalsToInTime (step G) a (some b) n)

theorem one (G : Generator) {a b : Cfg G} (h : step G a = some b) : Runs G a b 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩

theorem follow (G : Generator) {a b c : Cfg G} {m n : Nat} (h : Runs G a b m) (g : Runs G b c n) : Runs G a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (step G) m n a b (some c) h g⟩

theorem weaken (G : Generator) {a b : Cfg G} {m n : Nat} (h : Runs G a b m) (le : m ≤ n) : Runs G a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

def roundClock (G : Generator) (L : Nat) := SATProgramCertifyTranscriptTM.transcriptClock G L+4*L+6

private theorem row_injective (G : Generator) : Function.Injective (rowPhase G).slot := by
  intro x y h
  cases h
  rfl

local macro "rows_step" : tactic =>
  `(tactic| simp [step,TM2.step,TM2.stepAux,instructions,jump,finish,verdict,ready,done,bank,
      SATProgramCertifyTranscriptTM.word,SATProgramCertifyTranscriptTM.history,SATProgramCertifyTranscriptTM.index,
      SATProgramCertifyTranscriptTM.bank,SATProgramHistoryCallTM.saved,SATProgramHistoryCallTM.bank,
      Function.update,Sum.elim,Option.isSome,Option.getD,List.replicate_succ,List.head?] <;> congr <;> funext k <;>
    rcases k with (((k|k)|b)|k) <;>
    first | rfl | (cases k <;> first | rfl | rename_i x; cases x <;> rfl) | (cases b <;> rfl))

theorem choose_empty (G : Generator) (raw : List Bool) (n : Nat) :
    step G (start G raw [] n) = some (done G (bank G raw [] [] [] [] 0 (List.replicate n ()) []) true) := by
  cases n <;> rfl

theorem choose_zero (G : Generator) (raw witness : List Bool) :
    step G (start G raw witness 0) = some (done G (bank G raw [] [] witness [] 0 [] []) true) := rfl

private theorem choose_row (G : Generator) (raw rest : List Bool) (n : Nat) (b : Bool) :
    step G (start G raw (b::rest) (n+1)) = some (ready G .read raw [] [] (b::rest) [] 0 (List.replicate (n+1) ()) []) := rfl

private theorem read_cell (G : Generator) (raw rest rev : List Bool) (u count : List Unit) (b : Bool) :
    step G (ready G .read raw [] [] (b::rest) rev 0 (()::u) count) =
      some (ready G .read raw [] [] rest (b::rev) 0 u (()::count)) := by rows_step

private theorem read_end (G : Generator) (raw rest rev : List Bool) (count : List Unit) :
    step G (ready G .read raw [] [] rest rev 0 [] count) = some (ready G .rewind raw [] [] rest rev 0 [] count) := by rows_step

private theorem rewind_cell (G : Generator) (raw word rest rev : List Bool) (u count : List Unit) (b : Bool) :
    step G (ready G .rewind raw [] word rest (b::rev) 0 u (()::count)) =
      some (ready G .rewind raw [] (b::word) rest rev 0 (()::u) count) := by rows_step

private theorem rewind_end (G : Generator) (raw word rest : List Bool) (u : List Unit) :
    step G (ready G .rewind raw [] word rest [] 0 u []) =
      some ⟨some (.inl (.inr .next)),.inl (.inr none),bank G raw [] word rest [] 0 u []⟩ := by rows_step

private theorem history_cell (G : Generator) (raw word rest : List Bool) (u : List Unit) (i : Nat) (b : Bool) :
    step G (ready G .clearHistory raw (b::word) [] rest [] i u []) =
      some (ready G .clearHistory raw word [] rest [] i u []) := by rows_step

private theorem history_end (G : Generator) (raw rest : List Bool) (u : List Unit) (i : Nat) :
    step G (ready G .clearHistory raw [] [] rest [] i u []) =
      some (ready G .clearIndex raw [] [] rest [] i u []) := by rows_step

private theorem index_cell (G : Generator) (raw rest : List Bool) (u : List Unit) (i : Nat) :
    step G (ready G .clearIndex raw [] [] rest [] (i+1) u []) =
      some (ready G .clearIndex raw [] [] rest [] i u []) := by rows_step

private theorem index_end (G : Generator) (raw rest : List Bool) (u : List Unit) :
    step G (ready G .clearIndex raw [] [] rest [] 0 u []) = some (ready G .next raw [] [] rest [] 0 u []) := by rows_step

private theorem push_count (n : Nat) (count : List Unit) :
    List.replicate n () ++ ()::count = List.replicate (n+1) () ++ count := by
  rw [List.replicate_succ',List.append_assoc]
  rfl

private theorem read_run (G : Generator) (raw word rest rev : List Bool) (count : List Unit) :
    Runs G (ready G .read raw [] [] (word++rest) rev 0 (List.replicate word.length ()) count)
      (ready G .rewind raw [] [] rest (word.reverse++rev) 0 [] (List.replicate word.length ()++count)) (word.length+1) := by
  induction word generalizing rev count with
  | nil => exact one G (read_end G raw rest rev count)
  | cons b word ih =>
    have first := one G (read_cell G raw (word++rest) rev (List.replicate word.length ()) count b)
    have run := follow G first (ih (b::rev) (()::count))
    simpa only [List.length_cons,List.replicate_succ,List.cons_append,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append,push_count,Nat.add_comm 1 (word.length+1)] using run

private theorem rewind_run (G : Generator) (raw word rest rev : List Bool) (u : List Unit) :
    Runs G (ready G .rewind raw [] word rest rev 0 u (List.replicate rev.length ()))
      ⟨some (.inl (.inr .next)),.inl (.inr none),bank G raw [] (rev.reverse++word) rest [] 0 (List.replicate rev.length ()++u) []⟩
      (rev.length+1) := by
  induction rev generalizing word u with
  | nil => exact one G (rewind_end G raw word rest u)
  | cons b rev ih =>
    have first := one G (rewind_cell G raw word rest rev u (List.replicate rev.length ()) b)
    have run := follow G first (ih (b::word) (()::u))
    simpa only [List.length_cons,List.replicate_succ,List.cons_append,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append,push_count,Nat.add_comm 1 (rev.length+1)] using run

private theorem clear_history (G : Generator) (raw word rest : List Bool) (u : List Unit) (i : Nat) :
    Runs G (ready G .clearHistory raw word [] rest [] i u []) (ready G .clearIndex raw [] [] rest [] i u []) (word.length+1) := by
  induction word with
  | nil => exact one G (history_end G raw rest u i)
  | cons b word ih =>
    simpa only [List.length_cons,Nat.add_comm 1 (word.length+1)] using follow G (one G (history_cell G raw word rest u i b)) ih

private theorem clear_index (G : Generator) (raw rest : List Bool) (u : List Unit) (i : Nat) :
    Runs G (ready G .clearIndex raw [] [] rest [] i u []) (ready G .next raw [] [] rest [] 0 u []) (i+1) := by
  induction i with
  | zero => exact one G (index_end G raw rest u)
  | succ i ih =>
    simpa only [Nat.add_comm 1 (i+1)] using follow G (one G (index_cell G raw rest u i)) ih

private theorem prepared (G : Generator) (raw word rest : List Bool) (n : Nat) :
    StackPhaseLink.image (rowPhase G) (bank G raw [] [] rest [] 0 (List.replicate n ()) [])
      (SATProgramCertifyTranscriptTM.start G raw word) =
      ⟨some (.inl (.inr .next)),.inl (.inr none),bank G raw [] word rest [] 0 (List.replicate n ()) []⟩ := by
  have eq := StackPhaseLink.place_agrees (rowPhase G) (row_injective G) (bank G raw [] [] rest [] 0 (List.replicate n ()) [])
    (bank G raw [] word rest [] 0 (List.replicate n ()) []) (SATProgramCertifyTranscriptTM.start G raw word).stk
    (fun _ => rfl) (fun k h => by cases k with | inl k => exact False.elim (h ⟨k,rfl⟩) | inr k => cases k <;> rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem cleaned (G : Generator) (raw word rest : List Bool) (n : Nat) :
    StackPhaseLink.image (rowPhase G) (bank G raw [] [] rest [] 0 (List.replicate n ()) [])
      (SATProgramCertifyTranscriptTM.finished G raw word [] n true) =
      ⟨some (.inr .afterRow),.inl (.inr (some true)),bank G raw word [] rest [] n (List.replicate n ()) []⟩ := by
  have eq := StackPhaseLink.place_agrees (rowPhase G) (row_injective G) (bank G raw [] [] rest [] 0 (List.replicate n ()) [])
    (bank G raw word [] rest [] n (List.replicate n ()) []) (SATProgramCertifyTranscriptTM.finished G raw word [] n true).stk
    (fun _ => rfl) (fun k h => by cases k with | inl k => exact False.elim (h ⟨k,rfl⟩) | inr k => cases k <;> rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem enter_row (G : Generator) (raw word rest : List Bool) (nonempty : 0 < word.length) :
    Runs G (start G raw (word++rest) word.length)
      (StackPhaseLink.image (rowPhase G) (bank G raw [] [] rest [] 0 (List.replicate word.length ()) [])
        (SATProgramCertifyTranscriptTM.start G raw word)) (2*word.length+3) := by
  cases word with
  | nil => cases nonempty
  | cons b t =>
    let word := b::t
    have head := one G (choose_row G raw (t++rest) t.length b)
    have h := read_run G raw word rest [] []
    have r := rewind_run G raw [] rest word.reverse []
    simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at h r
    have run := follow G (follow G head h) r
    rw [prepared]
    have time (n : Nat) : 1+(n+1)+(n+1) = 2*n+3 := by omega
    exact time _ ▸ run

private theorem after_bad (G : Generator) (s : Tapes G) (c : SATProgramCertifyTranscriptTM.Cfg G)
    (halt : c.l = none) (bad : SATProgramCertifyTranscriptTM.verdict c.var ≠ some true) :
    step G (StackPhaseLink.image (rowPhase G) s c) =
      some (done G (StackPhaseLink.place (rowPhase G) s c.stk) false) := by
  obtain ⟨l,var,t⟩ := c
  change l = none at halt
  subst l
  rcases var with (r|r)
  · rfl
  · cases r with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true => exact False.elim (bad rfl)

/-- Consume one packed witness row, verify it with the actual SAT query
generator, and reset its history and index before reading the next row. -/
theorem run_round (G : Generator) {raw : List Bool} {I : ProgramRank.Instance} {header : RankHeaderTM.Header}
    (parsed : ProgramRank.readInstance raw = some I) (headed : RankHeaderTM.readHeader raw = some header)
    (v : Transcript I.queries) (rest : List Bool) (width : 0 < I.queries) :
    let input := start G header.circuits (List.ofFn v++rest) I.queries
    (Certified (ProgramRank.system G I) v → Runs G input (start G header.circuits rest I.queries) (roundClock G raw.length)) ∧
    (¬Certified (ProgramRank.system G I) v → ∃ c, Runs G input c (roundClock G raw.length) ∧ c.l = none ∧ verdict c.var = some false) := by
  let word := List.ofFn v
  let n := I.queries
  let L := raw.length
  let u := List.replicate n ()
  let safe := bank G header.circuits [] [] rest [] 0 u []
  obtain ⟨_,_,fits,_⟩ := SATProgramAllFieldsTM.header_info parsed headed
  have hen := enter_row G header.circuits word rest (by simpa [word] using width)
  have len : word.length = n := List.length_ofFn
  rw [len] at hen
  obtain ⟨c,ran,halt,correct,saved⟩ := SATProgramCertifyTranscriptTM.run_transcript G parsed headed v
  have lifted := StackPhaseLink.embed_run (rowPhase G) (row_injective G) (fun _ => rfl) safe
    (SATProgramCertifyTranscriptTM.instructions G) (instructions G) (fun _ => rfl) ran
  change Runs G _ _ (SATProgramCertifyTranscriptTM.transcriptClock G L) at lifted
  constructor
  · intro yes
    have shape := saved (correct.mpr yes)
    subst c
    change Runs G _ (StackPhaseLink.image (rowPhase G) safe (SATProgramCertifyTranscriptTM.finished G header.circuits word [] n true)) _ at lifted
    have leave : step G (StackPhaseLink.image (rowPhase G) safe (SATProgramCertifyTranscriptTM.finished G header.circuits word [] n true)) =
      some (ready G .clearHistory header.circuits word [] rest [] n u []) := by
      unfold safe
      rw [cleaned]
      rfl
    have hist := clear_history G header.circuits word rest u n
    rw [len] at hist
    have all := follow G (follow G (follow G (follow G hen lifted) (one G leave)) hist) (clear_index G header.circuits rest u n)
    exact weaken G all (by change _ ≤ roundClock G L; unfold roundClock; omega)
  · intro bad
    have exit := after_bad G safe c halt (fun yes => bad (correct.mp yes))
    have all := follow G (follow G hen lifted) (one G exit)
    exact ⟨_,weaken G all (by change _ ≤ roundClock G L; unfold roundClock; omega),rfl,rfl⟩

end

end NPOracle.SATProgramCertifyRowsTM
