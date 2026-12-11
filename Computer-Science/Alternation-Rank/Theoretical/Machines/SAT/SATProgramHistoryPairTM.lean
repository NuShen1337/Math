import Theoretical.Machines.SAT.SATProgramHistoryPairTMModel
import Theoretical.Machines.SAT.SATProgramHistoryCallTM
import Theoretical.Rank.SignedHistoryCompareTM

namespace NPOracle.SATProgramHistoryPairTM

open Turing StateTransition SATQueryCertificate

noncomputable section

set_option maxRecDepth 4096

private abbrev step (G : Generator) := TM2.step (instructions G)
private abbrev Runs (G : Generator) (a b : Cfg G) (n : Nat) :=
  Nonempty (EvalsToInTime (step G) a (some b) n)

private theorem one (G : Generator) {a b : Cfg G} (h : step G a = some b) : Runs G a b 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩

private theorem follow (G : Generator) {a b c : Cfg G} {m n : Nat} (h : Runs G a b m) (g : Runs G b c n) :
    Runs G a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (step G) m n a b (some c) h g⟩

private theorem widen (G : Generator) {a b : Cfg G} {m n : Nat} (h : Runs G a b m) (le : m ≤ n) : Runs G a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

private theorem compare_injective (G : Generator) : Function.Injective (comparePhase G).slot := by
  intro x y h
  cases h
  rfl

private theorem call_injective (G : Generator) (right : Bool) : Function.Injective (callSlot G right) := by
  intro x y eq
  by_cases h : x = .inl (.source .history)
  · subst x
    rcases y with (k|k)
    · cases k with
      | source j => cases j <;> cases eq; rfl
      | scratch j => cases eq
      | target j => cases eq
    · cases eq
  · have box (k : SATProgramHistoryCallTM.Stack G) (hk : k ≠ .inl (.source .history)) :
        callSlot G right k = .inr k := by
      rcases k with (j|j)
      · cases j with
        | source j => cases j <;> first | exact False.elim (hk rfl) | rfl
        | scratch j => rfl
        | target j => rfl
      · rfl
    rw [box x h] at eq
    by_cases g : y = .inl (.source .history)
    · subst y
      cases eq
    · rw [box y g] at eq
      exact Sum.inr.inj eq

private theorem compare_start (G : Generator) (raw : List Bool) (i : Nat) (rows : List SignedHistoryCompareTM.Row) :
    StackPhaseLink.image (comparePhase G) (tapes G raw i rows) (SignedHistoryCompareTM.start rows) =
      start G raw i rows := by
  have eq := StackPhaseLink.place_agrees (comparePhase G) (compare_injective G) (tapes G raw i rows)
    (tapes G raw i rows) (SignedHistoryCompareTM.start rows).stk (fun _ => rfl) (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem compare_done (G : Generator) (raw : List Bool) (i : Nat) (rows : List SignedHistoryCompareTM.Row) :
    StackPhaseLink.image (comparePhase G) (tapes G raw i rows) (SignedHistoryCompareTM.final rows) =
      ⟨some (compareDone G),.inl (SignedHistoryCompareTM.final rows).var,tapes G raw i rows⟩ := by
  have eq := StackPhaseLink.place_agrees (comparePhase G) (compare_injective G) (tapes G raw i rows)
    (tapes G raw i rows) (SignedHistoryCompareTM.final rows).stk (fun _ => rfl) (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private abbrev answerSlot (G : Generator) : Stack G := .inr (SATProgramHistoryCallTM.output G)

private def stamp (G : Generator) (raw : List Bool) (i : Nat) (rows : List SignedHistoryCompareTM.Row)
    (answer : List Bool) : Tapes G :=
  Function.update (tapes G raw i rows) (answerSlot G) answer

private theorem stamp_none (G : Generator) (raw : List Bool) (i : Nat) (rows : List SignedHistoryCompareTM.Row) :
    stamp G raw i rows [] = tapes G raw i rows := by
  unfold stamp
  exact Function.update_eq_self (a := answerSlot G) _

private theorem call_done_tapes (G : Generator) (raw : List Bool) (i : Nat) (rows : List SignedHistoryCompareTM.Row)
    (right : Bool) (result : Option Bool) :
    StackPhaseLink.place (callPhase G right) (tapes G raw i rows)
      (SATProgramHistoryCallTM.final G raw (historyBits right rows) i result).stk = stamp G raw i rows result.toList := by
  refine StackPhaseLink.place_agrees (callPhase G right) (call_injective G right) _ _ _ (fun k => ?_) (fun k miss => ?_)
  · rcases k with (k|(k|k))
    · cases k with
      | source j => cases j <;> simp [stamp,callPhase,callSlot] <;> rfl
      | scratch j => simp [stamp,callPhase,callSlot]; rfl
      | target j => simp [stamp,callPhase,callSlot]; rfl
    · simp [stamp,callPhase,callSlot]
      rfl
    · cases k
      change stamp G raw i rows result.toList (answerSlot G) = result.toList
      exact Function.update_self _ _ _
  · exact Function.update_of_ne (fun h => miss ⟨SATProgramHistoryCallTM.output G,h.symm⟩) _ _

private theorem call_initial_tapes (G : Generator) (raw : List Bool) (i : Nat) (rows : List SignedHistoryCompareTM.Row)
    (right : Bool) :
    StackPhaseLink.place (callPhase G right) (tapes G raw i rows)
      (SATProgramHistoryCallTM.start G raw (historyBits right rows) i).stk = tapes G raw i rows := by
  have eq : (SATProgramHistoryCallTM.start G raw (historyBits right rows) i).stk =
    (SATProgramHistoryCallTM.final G raw (historyBits right rows) i none).stk := by
    funext k
    rcases k with (k|(k|k)) <;> rfl
  rw [eq,call_done_tapes]
  exact stamp_none G raw i rows

private def enter (G : Generator) (raw : List Bool) (i : Nat) (rows : List SignedHistoryCompareTM.Row) (right : Bool) :=
  StackPhaseLink.image (callPhase G right) (tapes G raw i rows)
    (SATProgramHistoryCallTM.start G raw (historyBits right rows) i)

private theorem enter_eq (G : Generator) (raw : List Bool) (i : Nat) (rows : List SignedHistoryCompareTM.Row)
    (right : Bool) : enter G raw i rows right =
    ⟨some (.inr (.inl (right,.inl (0,false)))),.inr (.inl (.inl none)),tapes G raw i rows⟩ := by
  unfold enter StackPhaseLink.image
  rw [call_initial_tapes]
  rfl

private theorem launch (G : Generator) (raw : List Bool) (i : Nat) (rows : List SignedHistoryCompareTM.Row) :
    step G ⟨some (compareDone G),.inl (SignedHistoryCompareTM.final rows).var,tapes G raw i rows⟩ =
      some (if (SignedHistoryCompareTM.final rows).var.okay then enter G raw i rows false else final G raw i rows true) := by
  rw [enter_eq]
  cases h : (SignedHistoryCompareTM.final rows).var.okay <;>
    simp [step,TM2.step,TM2.stepAux,compareDone,instructions,comparePhase,h,beginCall,endWith,final]

private theorem after (G : Generator) (raw : List Bool) (i : Nat) (rows : List SignedHistoryCompareTM.Row)
    (right result : Bool) :
    step G (StackPhaseLink.image (callPhase G right) (tapes G raw i rows)
      (SATProgramHistoryCallTM.final G raw (historyBits right rows) i (some result))) =
      some (if right then final G raw i rows result
        else if result then enter G raw i rows true else final G raw i rows true) := by
  unfold StackPhaseLink.image
  rw [call_done_tapes,enter_eq]
  have head : stamp G raw i rows [result] (.inr (SATProgramHistoryCallTM.output G)) = [result] :=
    Function.update_self _ _ _
  have reset : Function.update (stamp G raw i rows [result]) (.inr (SATProgramHistoryCallTM.output G)) [] =
      tapes G raw i rows := by
    have idem := @Function.update_idem (Stack G) inferInstance (fun k => List (Alphabet G k))
      (answerSlot G) [result] [] (tapes G raw i rows)
    exact idem.trans (stamp_none G raw i rows)
  change some (TM2.stepAux (instructions G (afterCall G right)) (.inr (.inl (.inr (.inr (false,none)))))
    (stamp G raw i rows [result])) = _
  cases right <;> cases result <;>
    simp [TM2.stepAux,afterCall,instructions,bit,beginCall,endWith,final,head,List.head?,List.tail,Sum.elim,
      Option.isNone,Option.getD]
  all_goals first | exact reset | exact ⟨rfl,reset⟩

/-- Check the signed implication for one pair, using one shared program
field archive and one shared SAT workspace for both histories. The
workspace is physically empty again when the machine halts. -/
theorem run_pair_at (G : Generator) (raw : List Bool) (i size leftSolve rightSolve : Nat)
    (rows : List SignedHistoryCompareTM.Row) (l r : Bool)
    (first : Nonempty (EvalsToInTime (SATProgramHistoryCallTM.machine G).step
      (SATProgramHistoryCallTM.start G raw (historyBits false rows) i)
      (some (SATProgramHistoryCallTM.final G raw (historyBits false rows) i (some l)))
      (SATProgramHistoryCallTM.callTime G size leftSolve)))
    (second : Nonempty (EvalsToInTime (SATProgramHistoryCallTM.machine G).step
      (SATProgramHistoryCallTM.start G raw (historyBits true rows) i)
      (some (SATProgramHistoryCallTM.final G raw (historyBits true rows) i (some r)))
      (SATProgramHistoryCallTM.callTime G size rightSolve))) :
    let comparable := (SignedHistoryCompareTM.final rows).var.okay
    Nonempty (EvalsToInTime (machine G).step (start G raw i rows)
      (some (final G raw i rows (pairBit comparable l r))) (pairTime G rows.length size leftSolve rightSolve)) := by
  let b := (SignedHistoryCompareTM.final rows).var.okay
  have compare := StackPhaseLink.embed_run (comparePhase G) (compare_injective G) (fun _ => rfl)
    (tapes G raw i rows) SignedHistoryCompareTM.instructions (instructions G) (fun _ => rfl)
    (SignedHistoryCompareTM.run_compare rows)
  rw [compare_start,compare_done] at compare
  have h := launch G raw i rows
  change _ = some (if b then enter G raw i rows false else final G raw i rows true) at h
  change Runs G _ (final G raw i rows (pairBit b l r)) _
  cases hb : b with
  | false =>
    rw [hb] at h
    exact widen G (follow G compare (one G h)) (by unfold pairTime; omega)
  | true =>
    rw [hb] at h
    have a := StackPhaseLink.embed_run (callPhase G false) (call_injective G false) (fun _ => rfl)
      (tapes G raw i rows) (SATProgramHistoryCallTM.instructions G) (instructions G) (fun _ => rfl) first
    have firstCall := follow G (follow G compare (one G h)) a
    have s := after G raw i rows false l
    cases l with
    | false => exact widen G (follow G firstCall (one G s)) (by unfold pairTime; omega)
    | true =>
      have c := StackPhaseLink.embed_run (callPhase G true) (call_injective G true) (fun _ => rfl)
        (tapes G raw i rows) (SATProgramHistoryCallTM.instructions G) (instructions G) (fun _ => rfl) second
      have out := after G raw i rows true r
      have run := follow G (follow G (follow G firstCall (one G s)) c) (one G out)
      have clk (a b c : Nat) : a+1+b+1+c+1 = a+b+c+3 := by omega
      rw [clk] at run
      exact run

end

end NPOracle.SATProgramHistoryPairTM
