import Theoretical.Machines.SAT.SATProgramHistoryCallTMModel
import Theoretical.Machines.SAT.SATProgramFieldDecisionTM
import Theoretical.Machines.Core.StackClearTM
import Theoretical.Machines.Core.StackSnapshotTM
import Theoretical.Machines.Core.StackRunSize

namespace NPOracle.SATProgramHistoryCallTM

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

private theorem snap_injective (G : Generator) : Function.Injective (snapshotPhase G).slot := by
  intro x y h
  cases h
  rfl

theorem solver_injective (G : Generator) : Function.Injective (solverSlot G) := by
  intro x y e
  rcases x with x | x <;> rcases y with y | y
  · cases x <;> cases y <;> cases e <;> rfl
  · cases x <;> cases e
  · cases y <;> cases e
  · cases e
    rfl

private theorem frame_injective (G : Generator) : Function.Injective (SATProgramFieldDecisionTM.framePhase G).slot := by
  intro x y h
  cases h
  rfl

private def initialChild (raw history : List Bool) (i : Nat) (G : Generator) :
    SATProgramFieldDecisionTM.Tapes G
  | .inl .source => raw
  | .inl .index => List.replicate i ()
  | .inl .history => history
  | _ => []

private theorem local_start_tapes (G : Generator) (raw history : List Bool) (i : Nat)
    (k : SATProgramFieldDecisionTM.Stack G) :
    (SATProgramFieldDecisionTM.start G raw history i).stk k = initialChild raw history i G k := by
  cases k with
  | inl j =>
    have eq := StackPhaseLink.place_here (SATProgramFieldDecisionTM.framePhase G) (frame_injective G)
      (SATProgramFieldDecisionTM.blank G) (SATProgramFrameTM.start raw history i).stk j
    cases j <;> exact eq
  | inr j =>
    exact StackPhaseLink.place_other (SATProgramFieldDecisionTM.framePhase G) _ _ _ (by rintro ⟨s,e⟩; cases e)

private def seen (G : Generator) (raw history : List Bool) (i : Nat) (c : SATProgramFieldDecisionTM.Cfg G) :
    Tapes G := StackPhaseLink.place (solverPhase G) (saved G raw history i) c.stk

private theorem seen_here (G : Generator) (raw history : List Bool) (i : Nat)
    (c : SATProgramFieldDecisionTM.Cfg G) (k : SATProgramFieldDecisionTM.Stack G) :
    seen G raw history i c (solverSlot G k) = StackPhaseLink.encodeTape (solverPhase G) k (c.stk k) :=
  StackPhaseLink.place_here (solverPhase G) (solver_injective G) _ _ k

private theorem seen_else (G : Generator) (raw history : List Bool) (i : Nat)
    (c : SATProgramFieldDecisionTM.Cfg G) (k : Stack G) (h : ¬∃ j, solverSlot G j = k) :
    seen G raw history i c k = saved G raw history i k :=
  StackPhaseLink.place_other (solverPhase G) _ _ _ h

private theorem snapshot_entry (G : Generator) (raw history : List Bool) (i : Nat) :
    StackPhaseLink.image (snapshotPhase G) (saved G raw history i)
      (StackSnapshotTM.ready fields (0,false) (bank raw history i) (fun _ => []) emptyBank) = start G raw history i := by
  have tapes := StackPhaseLink.place_agrees (snapshotPhase G) (snap_injective G) (saved G raw history i)
    (saved G raw history i) (StackSnapshotTM.ready fields (0,false) (bank raw history i) (fun _ => []) emptyBank).stk
    (fun k => by cases k <;> rfl) (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [tapes]
  rfl

private theorem snapshot_exit (G : Generator) (raw history : List Bool) (i : Nat) :
    StackPhaseLink.image (snapshotPhase G) (saved G raw history i)
      (StackSnapshotTM.config fields none (bank raw history i) (fun _ => []) (bank raw history i)) =
      ⟨some (stage G 0),.inl none,seen G raw history i (SATProgramFieldDecisionTM.start G raw history i)⟩ := by
  let child := SATProgramFieldDecisionTM.start G raw history i
  have work (j : SATProgramFieldDecisionTM.Stack G) := (seen_here G raw history i child j)
  have tapes := StackPhaseLink.place_agrees (snapshotPhase G) (snap_injective G) (saved G raw history i)
    (seen G raw history i child) (StackSnapshotTM.config fields none (bank raw history i) (fun _ => []) (bank raw history i)).stk
    (fun k => by
      cases k with
      | source j =>
        apply seen_else
        rintro ⟨(k|k),e⟩
        · cases k <;> cases e
        · cases e
      | scratch j =>
        apply seen_else
        rintro ⟨(k|k),e⟩
        · cases k <;> cases e
        · cases e
      | target j =>
        have h (j : Input) := (work (.inl (frameStack j))).trans
          (congrArg (StackPhaseLink.encodeTape (solverPhase G) (.inl (frameStack j)))
            (local_start_tapes G raw history i (.inl (frameStack j))))
        cases j with
        | source => exact h .source
        | index => exact h .index
        | history => exact h .history)
    (fun k outside => by
      cases k with
      | inl j => exact False.elim (outside ⟨j,rfl⟩)
      | inr part =>
        cases part with
        | inl a =>
          have eql := (work a).trans (congrArg (StackPhaseLink.encodeTape (solverPhase G) a)
              (local_start_tapes G raw history i a))
          cases a with
          | inl j =>
            cases j with
            | source | index | history =>
              exact seen_else G raw history i child _ (by
                rintro ⟨(k|k),e⟩
                · cases k <;> cases e
                · cases e)
            | count | backward | output => exact eql
          | inr j => exact eql
        | inr j => exact seen_else G raw history i child _ (by
            rintro ⟨(k|k),e⟩
            · cases k <;> cases e
            · cases e))
  unfold StackPhaseLink.image
  rw [tapes]
  rfl

private theorem copy_for_solver (G : Generator) (raw history : List Bool) (i size : Nat)
    (rawSize : raw.length ≤ size) (histSize : history.length ≤ size) (indexSize : i ≤ size) :
    Runs G (start G raw history i)
      (StackPhaseLink.image (solverPhase G) (saved G raw history i) (SATProgramFieldDecisionTM.start G raw history i))
      (6*(size+1)+2) := by
  have sizes (j : Input) : (bank raw history i j).length ≤ size := by
    cases j with
    | source => exact rawSize
    | index => simpa [bank] using indexSize
    | history => exact histSize
  have copied := StackSnapshotTM.run_snapshot (Γ := InputAlphabet) fields (by decide) .source .history
    (bank raw history i) emptyBank size sizes
  have dup : StackSnapshotTM.targets fields (bank raw history i) emptyBank = bank raw history i := by
    funext k
    cases k <;> simp [StackSnapshotTM.targets,fields,emptyBank]
  rw [dup] at copied
  have lifted := StackPhaseLink.embed_run (snapshotPhase G) (snap_injective G) (fun _ => rfl)
    (saved G raw history i) (StackSnapshotTM.instructions (Γ := InputAlphabet) fields) (instructions G)
    (fun _ => rfl) copied
  rw [snapshot_entry G raw history i,snapshot_exit G raw history i] at lifted
  have init : step G ⟨some (stage G 0),.inl none,seen G raw history i (SATProgramFieldDecisionTM.start G raw history i)⟩ =
      some (StackPhaseLink.image (solverPhase G) (saved G raw history i)
        (SATProgramFieldDecisionTM.start G raw history i)) := rfl
  have joined := follow G lifted (one G init)
  have clk : fields.length*(2*(size+1))+1+1 = 6*(size+1)+2 := by simp [fields]; omega
  exact clk ▸ joined

private def withVerdict (G : Generator) (raw history : List Bool) (i : Nat) (result : Option Bool) : Tapes G :=
  (final G raw history i result).stk

private theorem put_verdict (G : Generator) (raw history : List Bool) (i : Nat)
    (c : SATProgramFieldDecisionTM.Cfg G) (halt : c.l = none) (result : Option Bool)
    (out : c.stk (.inr (.inr .answer)) = result.toList) :
    step G (StackPhaseLink.image (solverPhase G) (saved G raw history i) c) =
      some (StackPhaseLink.image (clearPhase G) (withVerdict G raw history i result)
        (StackClearTM.ready (clearSlots G) 0 c.stk)) := by
  let t := seen G raw history i c
  have outputEmpty : t (output G) = [] := seen_else G raw history i c _ (by
    rintro ⟨(j|j),e⟩
    · cases j <;> cases e
    · cases e)
  have got : t (verdictStack G) = result.toList := (seen_here G raw history i c (.inr (.inr .answer))).trans out
  let set : Tapes G := Function.update t (output G) result.toList
  have fixed : StackPhaseLink.place (clearPhase G) (withVerdict G raw history i result) c.stk = set := by
    refine StackPhaseLink.place_agrees (clearPhase G) (solver_injective G) _ _ _ (fun j => ?_) (fun k h => ?_)
    · have distinct : solverSlot G j ≠ output G := by
        rcases j with j|j
        · cases j <;> intro e <;> cases e
        · intro e
          cases e
      exact (Function.update_of_ne distinct _ _).trans (seen_here G raw history i c j)
    · by_cases eq : k = output G
      · subst k
        exact Function.update_self _ _ _
      · exact (Function.update_of_ne eq _ _).trans ((seen_else G raw history i c k h).trans (by
          rcases k with k|(k|k)
          · rfl
          · rfl
          · exact False.elim (eq (by cases k; rfl))))
  unfold StackPhaseLink.image
  rw [halt]
  change some (TM2.stepAux (instructions G (stage G 1)) (.inr (.inl c.var)) t) =
    some ⟨some (.inr (.inr (.inl 0))),.inr (.inr (false,none)),
      StackPhaseLink.place (clearPhase G) (withVerdict G raw history i result) c.stk⟩
  rw [fixed]
  cases result with
  | none =>
    simp [instructions,stage,TM2.stepAux,answer,got,set,List.head?,Option.isSome]
    exact (Function.update_eq_self (a := output G) t).symm.trans
      (congrArg (Function.update t (output G)) outputEmpty)
  | some b =>
    simp [instructions,stage,TM2.stepAux,answer,got,set,List.head?,Option.isSome,Option.getD,outputEmpty]
    rfl

private theorem finished (G : Generator) (raw history : List Bool) (i : Nat)
    (c : SATProgramFieldDecisionTM.Cfg G) (result : Option Bool) :
    step G (StackPhaseLink.image (clearPhase G) (withVerdict G raw history i result)
      (StackClearTM.final (clearSlots G) c.stk)) = some (final G raw history i result) := by
  have all (j : SATProgramFieldDecisionTM.Stack G) : j ∈ clearSlots G := by
    let := G.machine.kFin
    simp [clearSlots]
  have tapes := StackPhaseLink.place_agrees (clearPhase G) (solver_injective G)
    (withVerdict G raw history i result) (withVerdict G raw history i result)
    (StackClearTM.final (clearSlots G) c.stk).stk (fun j => by
      rw [show (StackClearTM.final (clearSlots G) c.stk).stk j = [] by
        simp [StackClearTM.final,StackClearTM.erased,all]]
      rcases j with (j|j)
      · cases j <;> rfl
      · rfl) (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [tapes]
  rfl

/-- Snapshot the field stream and history, run the original local generator
and SAT solver, retain the verdict on its own tape, and physically clear all
solver stacks. The archives and reusable workspace have the same contents
at exit as at entry. -/
theorem run_call_at (G : Generator) (raw history : List Bool) (i size solve : Nat)
    (rawSize : raw.length ≤ size) (histSize : history.length ≤ size) (indexSize : i ≤ size)
    (c : SATProgramFieldDecisionTM.Cfg G) (halt : c.l = none) (result : Option Bool)
    (out : c.stk (.inr (.inr .answer)) = result.toList)
    (ran : Nonempty (EvalsToInTime (SATProgramFieldDecisionTM.machine G).step
      (SATProgramFieldDecisionTM.start G raw history i) (some c) solve)) :
    Nonempty (EvalsToInTime (machine G).step (start G raw history i)
      (some (final G raw history i result)) (callTime G size solve)) := by
  let M := SATProgramFieldDecisionTM.machine G
  let growth := size+solve*StackRunSize.machineBound M
  let := G.machine.kFin
  let := G.machine.kDecidableEq
  have first := copy_for_solver G raw history i size rawSize histSize indexSize
  have second := StackPhaseLink.embed_run (solverPhase G) (solver_injective G) (fun _ => rfl)
    (saved G raw history i) (SATProgramFieldDecisionTM.instructions G) (instructions G) (fun _ => rfl) ran
  have grab := one G (put_verdict G raw history i c halt result out)
  have initial (k : SATProgramFieldDecisionTM.Stack G) :
      ((SATProgramFieldDecisionTM.start G raw history i).stk k).length ≤ size := by
    rw [local_start_tapes]
    rcases k with (k|k)
    · cases k <;> simp [initialChild,rawSize,histSize,indexSize]
    · exact Nat.zero_le _
  have bounded (k : SATProgramFieldDecisionTM.Stack G) : (c.stk k).length ≤ growth :=
    (StackRunSize.length_after_run M ran k).trans (Nat.add_le_add_right (initial k) _)
  have erased := @StackClearTM.run_clear (SATProgramFieldDecisionTM.Stack G) (SATProgramFieldDecisionTM.Alphabet G)
    _ _ (clearSlots G) (.inl .source) (.inl .source) (inferInstanceAs (Fintype Bool)) c.stk growth bounded
  have fourth := StackPhaseLink.embed_run (clearPhase G) (solver_injective G) (fun _ => rfl)
    (withVerdict G raw history i result) (StackClearTM.instructions (clearSlots G)) (instructions G)
    (fun _ => rfl) erased
  have exit := one G (finished G raw history i c result)
  have whole := follow G (follow G (follow G (follow G first second) grab) fourth) exit
  have clock (a b c : Nat) : (a+2)+b+1+(c+1)+1 = a+b+c+5 := by omega
  rw [clock] at whole
  exact whole

/-- A valid selection computes the exact SAT verdict and preserves the
field archive for another history, with a clock that includes cleanup. -/
theorem run_call (G : Generator) (raw program suffix history : List Bool) (i size : Nat)
    (rawSize : raw.length ≤ size) (histSize : history.length ≤ size) (indexSize : i ≤ size)
    (selected : SATProgramFrameTM.select i raw = some (program,suffix)) :
    let input := frame program history
    let solve := SATProgramFrameTM.timeBound raw history + 2 ^ (SATGeneratedDecisionTM.exponent G).eval input.length + 2
    Nonempty (EvalsToInTime (machine G).step (start G raw history i)
      (some (final G raw history i (some (decideWord (G.generate input))))) (callTime G size solve)) := by
  obtain ⟨c,ran,halt,_,out⟩ := SATProgramFieldDecisionTM.run_selected_decision G i raw program suffix history selected
  exact run_call_at G raw history i size _ rawSize histSize indexSize c halt _ out ran

end

end NPOracle.SATProgramHistoryCallTM
