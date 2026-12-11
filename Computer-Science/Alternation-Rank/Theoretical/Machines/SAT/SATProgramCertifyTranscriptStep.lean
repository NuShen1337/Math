import Theoretical.Machines.SAT.SATProgramCertifyTranscriptTMModel
import Theoretical.Machines.SAT.SATProgramAllFieldsRound

namespace NPOracle.SATProgramCertifyTranscriptTM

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

private theorem call_injective (G : Generator) : Function.Injective (callPhase G).slot := by
  intro x y h
  cases h
  rfl

local macro "archive_step" : tactic =>
  `(tactic| simp [step,TM2.step,TM2.stepAux,instructions,jump,finish,verdict,ready,finished,bank,word,history,index,scratch,
      SATProgramHistoryCallTM.saved,SATProgramHistoryCallTM.bank,Function.update,Sum.elim,Option.isSome,Option.getD] <;>
    congr <;> funext k <;> rcases k with ((k|k)|b) <;>
    first | rfl | (cases k <;> first | rfl | rename_i t; cases t <;> rfl) | (cases b <;> rfl))

private theorem choose_false (G : Generator) (raw past rest : List Bool) (i : Nat) :
    step G (ready G .next raw past (false::rest) [] i) = some (ready G (.reverse false) raw past rest [] i) := by
  archive_step

theorem choose_done (G : Generator) (raw past : List Bool) (i : Nat) :
    step G (ready G .next raw past [] [] i) = some (finished G raw past [] i true) := by
  archive_step

private theorem reverse_cell (G : Generator) (raw past rest rev : List Bool) (i : Nat) (b x : Bool) :
    step G (ready G (.reverse b) raw (x::past) rest rev i) = some (ready G (.reverse b) raw past rest (x::rev) i) := by
  archive_step

private theorem reverse_done (G : Generator) (raw rest rev : List Bool) (i : Nat) (b : Bool) :
    step G (ready G (.reverse b) raw [] rest rev i) = some (ready G .restore raw [b] rest rev i) := by
  archive_step

private theorem restore_cell (G : Generator) (raw past rest rev : List Bool) (i : Nat) (x : Bool) :
    step G (ready G .restore raw past rest (x::rev) i) = some (ready G .restore raw (x::past) rest rev i) := by
  archive_step

private theorem restore_done (G : Generator) (raw past rest : List Bool) (i : Nat) :
    step G (ready G .restore raw past rest [] i) = some (ready G .next raw past rest [] (i+1)) := by
  archive_step

private theorem reverse_run (G : Generator) (raw past rest rev : List Bool) (i : Nat) (b : Bool) :
    Runs G (ready G (.reverse b) raw past rest rev i) (ready G .restore raw [b] rest (past.reverse++rev) i)
      (past.length+1) := by
  induction past generalizing rev with
  | nil => exact one G (reverse_done G raw rest rev i b)
  | cons x past ih =>
    have run := follow G (one G (reverse_cell G raw past rest rev i b x)) (ih (x::rev))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_comm 1 (past.length+1)] using run

private theorem restore_run (G : Generator) (raw past rest rev : List Bool) (i : Nat) :
    Runs G (ready G .restore raw past rest rev i) (ready G .next raw (rev.reverse++past) rest [] (i+1))
      (rev.length+1) := by
  induction rev generalizing past with
  | nil => exact one G (restore_done G raw past rest i)
  | cons x rev ih =>
    have run := follow G (one G (restore_cell G raw past rest rev i x)) (ih (x::past))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_comm 1 (rev.length+1)] using run

private theorem append_history (G : Generator) (raw past rest : List Bool) (i : Nat) (b : Bool) :
    Runs G (ready G (.reverse b) raw past rest [] i) (ready G .next raw (past++[b]) rest [] (i+1)) (2*past.length+2) := by
  have h := reverse_run G raw past rest [] i b
  rw [List.append_nil] at h
  have h := follow G h (restore_run G raw [b] rest past.reverse i)
  have clock (n : Nat) : n+1+(n+1) = 2*n+2 := by omega
  simpa only [List.reverse_reverse,List.length_reverse,clock] using h

private theorem call_initial (G : Generator) (raw past rest : List Bool) (i : Nat) :
    StackPhaseLink.image (callPhase G) (bank G raw past rest [] i) (SATProgramHistoryCallTM.start G raw past i) =
      ⟨some (.inl (.inl (0,false))),.inl (.inl none),bank G raw past rest [] i⟩ := by
  have h := StackPhaseLink.place_agrees (callPhase G) (call_injective G) (bank G raw past rest [] i)
    (bank G raw past rest [] i) (SATProgramHistoryCallTM.start G raw past i).stk (fun _ => rfl) (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def tested (G : Generator) (raw past rest : List Bool) (i : Nat) (b : Bool) : Tapes G :=
  Function.update (bank G raw past rest [] i) (.inl (SATProgramHistoryCallTM.output G)) [b]

private theorem call_final (G : Generator) (raw past rest : List Bool) (i : Nat) (b : Bool) :
    StackPhaseLink.image (callPhase G) (bank G raw past rest [] i) (SATProgramHistoryCallTM.final G raw past i (some b)) =
      ⟨some (.inr .afterQuery),.inl (.inr (.inr (false,none))),tested G raw past rest i b⟩ := by
  have tapes := StackPhaseLink.place_agrees (callPhase G) (call_injective G) (bank G raw past rest [] i)
    (tested G raw past rest i b) (SATProgramHistoryCallTM.final G raw past i (some b)).stk (fun k => by
      rcases k with (k|(k|k))
      · simp [tested,callPhase,SATProgramHistoryCallTM.output]
        rfl
      · simp [tested,callPhase,SATProgramHistoryCallTM.output]
        rfl
      · cases k
        exact Function.update_self _ _ _) (fun k miss =>
      Function.update_of_ne (fun h => miss ⟨SATProgramHistoryCallTM.output G,h.symm⟩) _ _)
  unfold StackPhaseLink.image
  rw [tapes]
  rfl

private theorem launch (G : Generator) (raw past rest : List Bool) (i : Nat) :
    step G (ready G .next raw past (true::rest) [] i) = some
      (StackPhaseLink.image (callPhase G) (bank G raw past rest [] i) (SATProgramHistoryCallTM.start G raw past i)) := by
  rw [call_initial]
  archive_step

private theorem tested_branch (G : Generator) (raw past rest : List Bool) (i : Nat) (b : Bool) :
    step G (StackPhaseLink.image (callPhase G) (bank G raw past rest [] i) (SATProgramHistoryCallTM.final G raw past i (some b))) =
      some (if b then ready G (.reverse true) raw past rest [] i else finished G raw past rest i false) := by
  rw [call_final]
  have bit : tested G raw past rest i b (.inl (SATProgramHistoryCallTM.output G)) = [b] := Function.update_self _ _ _
  have pop : Function.update (tested G raw past rest i b) (.inl (SATProgramHistoryCallTM.output G)) [] =
      bank G raw past rest [] i := by
    let k : Stack G := .inl (SATProgramHistoryCallTM.output G)
    have e := @Function.update_idem (Stack G) inferInstance (fun k => List (Alphabet G k)) k [b] [] (bank G raw past rest [] i)
    exact e.trans (Function.update_eq_self (a := k) _)
  cases b <;> simp [step,TM2.step,TM2.stepAux,instructions,verdict,jump,finish,ready,finished,Sum.elim,
    bit,List.head?,List.tail]
  · exact congrArg (fun s : Tapes G => (⟨none,.inr (some false),s⟩ : Cfg G)) pop
  · exact congrArg (fun s : Tapes G => (⟨some (.inr (.reverse true)),.inr none,s⟩ : Cfg G)) pop

/-- Check a claimed query answer using its preceding transcript bits.
Only a claimed true answer invokes the actual SAT interpreter. On success,
the history is extended in its original order and the index is advanced. -/
theorem run_coordinate (G : Generator) {raw : List Bool} {I : ProgramRank.Instance} {header : RankHeaderTM.Header}
    (parsed : ProgramRank.readInstance raw = some I) (headed : RankHeaderTM.readHeader raw = some header)
    (i : Fin I.queries) (h : History i) (b : Bool) (rest : List Bool) :
    let past := List.ofFn h
    let ok := !b || ProgramRank.localBit G I i h
    Runs G (ready G .next header.circuits past (b::rest) [] i.val)
      (if ok then ready G .next header.circuits (past++[b]) rest [] (i.val+1)
        else finished G header.circuits past rest i.val false)
      (coordinateClock G raw.length (ProgramRank.localFieldTime G raw.length)) := by
  let past := List.ofFn h
  let L := raw.length
  let solve := ProgramRank.localFieldTime G L
  obtain ⟨_,_,width,fieldSize⟩ := SATProgramAllFieldsTM.header_info parsed headed
  have wi : i.val ≤ L := i.isLt.le.trans width
  have hp : past.length ≤ L := by simpa only [past,List.length_ofFn] using wi
  cases b with
  | false =>
    have run := follow G (one G (choose_false G header.circuits past rest i.val))
      (append_history G header.circuits past rest i.val false)
    exact weaken G run (by change _ ≤ coordinateClock G L solve; unfold coordinateClock; omega)
  | true =>
    obtain ⟨h',_,read,c,ran,stop,_,out⟩ := ProgramRank.run_local_field G parsed i h
    have eq := Option.some.inj (read.symm.trans headed)
    subst h'
    let b := ProgramRank.localBit G I i h
    have child := SATProgramHistoryCallTM.run_call_at G header.circuits past i.val L solve fieldSize hp wi c stop (some b) out ran
    have checked := StackPhaseLink.embed_run (callPhase G) (call_injective G) (fun _ => rfl)
      (bank G header.circuits past rest [] i.val) (SATProgramHistoryCallTM.instructions G) (instructions G) (fun _ => rfl) child
    have prep := one G (launch G header.circuits past rest i.val)
    have last := tested_branch G header.circuits past rest i.val b
    cases hb : b with
    | false =>
      rw [hb] at checked
      simp only [hb,Bool.false_eq_true,ite_false] at last
      have run := follow G (follow G prep checked) (one G last)
      change Runs G _ (if b then _ else _) _
      simp only [hb,Bool.false_eq_true,ite_false]
      exact weaken G run (by change _ ≤ coordinateClock G L solve; unfold coordinateClock; omega)
    | true =>
      rw [hb] at checked
      simp only [hb,ite_true] at last
      have run := follow G (follow G (follow G prep checked) (one G last))
        (append_history G header.circuits past rest i.val true)
      change Runs G _ (if b then _ else _) _
      simp only [hb,ite_true]
      exact weaken G run (by change _ ≤ coordinateClock G L solve; unfold coordinateClock; omega)

end

end NPOracle.SATProgramCertifyTranscriptTM
