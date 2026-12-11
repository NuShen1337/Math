import Theoretical.Machines.SAT.SATExhaustiveTMModel
import Theoretical.Machines.Core.FixedWidthCounterTM
import Theoretical.Machines.Core.StackSnapshotTM
import Theoretical.Machines.Core.StackClearTM
import Theoretical.Machines.Core.StackRunSize

namespace NPOracle.SATExhaustiveTM

open Turing StateTransition

noncomputable section

set_option maxRecDepth 4096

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

private theorem snapshot_injective : Function.Injective snapshotPhase.slot := by
  intro x y h
  cases x with
  | source x => cases x <;> cases y <;> rename_i b <;> cases b <;> cases h <;> rfl
  | scratch x => cases x <;> cases y <;> rename_i b <;> cases b <;> cases h <;> rfl
  | target x => cases x <;> cases y <;> rename_i b <;> cases b <;> cases h <;> rfl
private theorem verifier_injective : Function.Injective checkPhase.slot := by
  intro x y h
  cases h
  rfl
private theorem clear_injective : Function.Injective clearPhase.slot := by
  intro x y h
  cases h
  rfl
private theorem counter_injective : Function.Injective counterPhase.slot := by
  intro x y h
  cases x <;> cases y <;> cases h <;> rfl
private theorem prepare_injective : Function.Injective SATWitnessVerificationTM.prepare.slot := by
  intro x y h
  cases h
  rfl

private def bank (word bits : List Bool) : BitsBank := fun b => if b then bits else word
private def blank : BitsBank := fun _ => []
private def savedCheck (word bits : List Bool) (c : SATWitnessVerificationTM.Cfg) : Tapes :=
  StackPhaseLink.place checkPhase (saved word bits) c.stk

private def verificationTapes (word bits : List Bool) : ∀ k : VerifierStack, List (VerifierAlphabet k)
  | .prepare .query => word
  | .prepare .witness => bits
  | _ => []

private theorem check_start_tape (word bits : List Bool) (k : VerifierStack) :
    (SATWitnessVerificationTM.start word bits).stk k = verificationTapes word bits k := by
  cases k with
  | prepare j =>
    cases j <;> exact StackPhaseLink.place_here SATWitnessVerificationTM.prepare prepare_injective
      _ (SATWitnessPreparationTM.start word bits).stk _
  | evaluate j =>
    exact StackPhaseLink.place_other SATWitnessVerificationTM.prepare _ _ _
      (by rintro ⟨a,e⟩; cases e)

private theorem check_tape (word bits : List Bool) (c : SATWitnessVerificationTM.Cfg) (k : VerifierStack) :
    savedCheck word bits c (.checker k) = c.stk k :=
  StackPhaseLink.place_here checkPhase verifier_injective _ _ k

private theorem check_archive (word bits : List Bool) (c : SATWitnessVerificationTM.Cfg) (k : Stack)
    (outside : ¬ ∃ j, Stack.checker j = k) : savedCheck word bits c k = saved word bits k :=
  StackPhaseLink.place_other checkPhase _ _ _ outside

private theorem snapshot_entry (word bits : List Bool) :
    StackPhaseLink.image snapshotPhase (saved word bits)
      (StackSnapshotTM.ready copySlots (0,false) (bank word bits) blank blank) = ready word bits := by
  have tapes := StackPhaseLink.place_agrees snapshotPhase snapshot_injective (saved word bits) (saved word bits)
    (StackSnapshotTM.ready copySlots (0,false) (bank word bits) blank blank).stk (fun k => by
      cases k <;> rename_i b <;> cases b <;> rfl) (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [tapes]
  rfl

private theorem snapshot_exit (word bits : List Bool) :
    StackPhaseLink.image snapshotPhase (saved word bits)
      (StackSnapshotTM.config copySlots none (bank word bits) blank (bank word bits)) =
      ⟨some .startCheck,.snapshot none,savedCheck word bits (SATWitnessVerificationTM.start word bits)⟩ := by
  let check := SATWitnessVerificationTM.start word bits
  have tapes := StackPhaseLink.place_agrees snapshotPhase snapshot_injective (saved word bits)
    (savedCheck word bits check) (StackSnapshotTM.config copySlots none (bank word bits) blank (bank word bits)).stk
    (fun k => by
      cases k with
      | source b => cases b <;> exact check_archive word bits check _ (by rintro ⟨j,e⟩; cases e)
      | scratch b => cases b <;> exact check_archive word bits check _ (by rintro ⟨j,e⟩; cases e)
      | target b => cases b <;> exact (check_tape word bits check _).trans (check_start_tape word bits _))
    (fun k outside => by
      cases k with
      | checker j =>
        rw [check_tape,check_start_tape]
        cases j with
        | evaluate _ => rfl
        | prepare j =>
          cases j with
          | query => exact False.elim (outside ⟨.target false,rfl⟩)
          | witness => exact False.elim (outside ⟨.target true,rfl⟩)
          | _ => rfl
      | _ => exact check_archive word bits check _ (by rintro ⟨j,e⟩; cases e))
  unfold StackPhaseLink.image
  rw [tapes]
  rfl

private theorem enter_check (word bits : List Bool) :
    step ⟨some .startCheck,.snapshot none,savedCheck word bits (SATWitnessVerificationTM.start word bits)⟩ =
      some (StackPhaseLink.image checkPhase (saved word bits) (SATWitnessVerificationTM.start word bits)) := rfl

private theorem copy_for_verifier (word bits : List Bool) (width : bits.length ≤ word.length) :
    RunsIn (ready word bits)
      (StackPhaseLink.image checkPhase (saved word bits) (SATWitnessVerificationTM.start word bits))
      (4*(word.length+1)+2) := by
  let A : Bool → Type := fun _ => Bool
  have memLen (i : Bool) : (bank word bits i).length ≤ word.length := by
    cases i with
    | false => exact le_rfl
    | true => exact width
  have copy := StackSnapshotTM.run_snapshot (Γ := A) copySlots (by decide) false true
    (bank word bits) blank word.length memLen
  have targets : StackSnapshotTM.targets copySlots (bank word bits) blank = bank word bits := by
    funext k
    cases k <;> simp [StackSnapshotTM.targets,copySlots,blank]
  rw [targets] at copy
  have lifted := StackPhaseLink.embed_run snapshotPhase snapshot_injective (fun _ => rfl) (saved word bits)
    (StackSnapshotTM.instructions (Γ := A) copySlots) instructions (fun _ => rfl) copy
  have copied : RunsIn (ready word bits)
      ⟨some .startCheck,.snapshot none,savedCheck word bits (SATWitnessVerificationTM.start word bits)⟩
      (copySlots.length*(2*(word.length+1))+1) := by
    rw [← snapshot_entry word bits,← snapshot_exit word bits]
    exact lifted
  have run := follow copied (one (enter_check word bits))
  have clock : copySlots.length*(2*(word.length+1))+1+1 = 4*(word.length+1)+2 := by
    simp only [copySlots,List.length_cons,List.length_nil]
    omega
  rw [clock] at run
  exact run

private theorem finish_checked (word bits : List Bool) (c : SATWitnessVerificationTM.Cfg) (halt : c.l = none)
    (out : c.stk (.evaluate .results) = [] ∨ c.stk (.evaluate .results) = [true]) :
    ∃ d : Cfg, RunsIn (StackPhaseLink.image checkPhase (saved word bits) c) d 1 ∧
      d.l = none ∧ d.stk .answer = [(! (c.stk (.evaluate .results)).isEmpty)] := by
  let t := savedCheck word bits c
  have answer : t .answer = [] := check_archive word bits c _ (by rintro ⟨j,e⟩; cases e)
  have result : t (.checker (.evaluate .results)) = c.stk (.evaluate .results) := check_tape word bits c _
  rcases out with empty | yes
  · let d := done false t
    have h : step (StackPhaseLink.image checkPhase (saved word bits) c) = some d := by
      unfold StackPhaseLink.image
      rw [halt]
      change some (TM2.stepAux (instructions .outcome) (.check c.var) t) = some d
      simp [instructions,TM2.stepAux,readBit,finish,done,d,answer,result,empty,List.head?]
    exact ⟨d,one h,rfl,by simp [d,done,empty]⟩
  · let d := done true t
    have h : step (StackPhaseLink.image checkPhase (saved word bits) c) = some d := by
      unfold StackPhaseLink.image
      rw [halt]
      change some (TM2.stepAux (instructions .outcome) (.check c.var) t) = some d
      simp [instructions,TM2.stepAux,readBit,finish,done,d,answer,result,yes,List.head?]
    exact ⟨d,one h,rfl,by simp [d,done,yes]⟩

private theorem localBudget (length verify clean : Nat) :
    4*(length+1)+2+verify+1 ≤ 10*length+verify+clean+20 := by omega

theorem run_round_halt (word bits : List Bool) (width : bits.length ≤ word.length)
    (c : SATWitnessVerificationTM.Cfg)
    (actual : Nonempty (EvalsToInTime SATWitnessVerificationTM.machine.step
      (SATWitnessVerificationTM.start word bits) (some c) (SATWitnessVerificationTM.timeBound word.length)))
    (halt : c.l = none) (out : c.stk (.evaluate .results) = [] ∨ c.stk (.evaluate .results) = [true]) :
    ∃ d : Cfg, Nonempty (EvalsToInTime machine.step (ready word bits) (some d) (cycleTime word.length)) ∧
      d.l = none ∧ d.stk .answer = [(!(c.stk (.evaluate .results)).isEmpty)] := by
  have a := copy_for_verifier word bits width
  have b := StackPhaseLink.embed_run checkPhase verifier_injective (fun _ => rfl) (saved word bits)
    SATWitnessVerificationTM.instructions instructions (fun _ => rfl) actual
  obtain ⟨d,finishRun,stopped,result⟩ := finish_checked word bits c halt out
  exact ⟨d,widen (follow (follow a b) finishRun) (localBudget _ _ _),stopped,result⟩

private theorem enter_clear (word bits : List Bool) (c : SATWitnessVerificationTM.Cfg) (halt : c.l = none)
    (out : c.stk (.evaluate .results) = [false]) :
    step (StackPhaseLink.image checkPhase (saved word bits) c) =
      some (StackPhaseLink.image clearPhase (saved word bits) (StackClearTM.ready clearSlots 0 c.stk)) := by
  let tapes := savedCheck word bits c
  have result : tapes (.checker (.evaluate .results)) = [false] := (check_tape word bits c _).trans out
  unfold StackPhaseLink.image
  rw [halt]
  change some (TM2.stepAux (instructions .outcome) (.check c.var) tapes) = some ⟨some (.clear 0),.clear false,tapes⟩
  simp [instructions,TM2.stepAux,readBit,jump,List.head?,result]

private theorem clear_exit (word bits : List Bool) (c : SATWitnessVerificationTM.Cfg) :
    StackPhaseLink.image clearPhase (saved word bits) (StackClearTM.final clearSlots c.stk) =
      ⟨some .startCounter,.clear false,saved word bits⟩ := by
  have reset (k : VerifierStack) : (StackClearTM.final clearSlots c.stk).stk k = [] := by
    simp [StackClearTM.final,StackClearTM.erased,clearSlots]
  have tape := StackPhaseLink.place_agrees clearPhase clear_injective (saved word bits) (saved word bits)
    (StackClearTM.final clearSlots c.stk).stk (fun k => by
      change [] = (StackClearTM.final clearSlots c.stk).stk k
      exact (reset k).symm) (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [tape]
  rfl

private theorem enter_counter (word bits : List Bool) :
    step ⟨some .startCounter,.clear false,saved word bits⟩ =
      some (StackPhaseLink.image counterPhase (saved word bits) (FixedWidthCounterTM.start bits)) := by
  have tapes := StackPhaseLink.place_agrees counterPhase counter_injective (saved word bits) (saved word bits)
    (FixedWidthCounterTM.start bits).stk (fun k => by cases k <;> rfl) (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [tapes]
  rfl

private def reachedCounter (word bits : List Bool) : Cfg :=
  StackPhaseLink.image counterPhase (saved word bits) (FixedWidthCounterTM.final bits [])

private theorem clock_counter (length bits verify erase : Nat) (width : bits ≤ length) :
    4*(length+1)+2+verify+1+erase+1+(2*bits+2)+1 ≤ 10*length+verify+erase+20 := by omega

private theorem through_counter (word bits : List Bool) (width : bits.length ≤ word.length)
    (c : SATWitnessVerificationTM.Cfg)
    (actual : Nonempty (EvalsToInTime SATWitnessVerificationTM.machine.step
      (SATWitnessVerificationTM.start word bits) (some c) (SATWitnessVerificationTM.timeBound word.length)))
    (halt : c.l = none) (out : c.stk (.evaluate .results) = [false]) :
    RunsIn (ready word bits) (reachedCounter word bits)
      (4*(word.length+1)+2+SATWitnessVerificationTM.timeBound word.length+1+
        (clearSlots.length*(checkTapeBound word.length+1)+1)+1+(2*bits.length+2)) := by
  have a := copy_for_verifier word bits width
  have b := StackPhaseLink.embed_run checkPhase verifier_injective (fun _ => rfl) (saved word bits)
    SATWitnessVerificationTM.instructions instructions (fun _ => rfl) actual
  have cstep := one (enter_clear word bits c halt out)
  have startSize (k : VerifierStack) : ((SATWitnessVerificationTM.start word bits).stk k).length ≤ word.length := by
    rw [check_start_tape]
    cases k with
    | prepare j => cases j <;> first | exact width | exact le_rfl | exact Nat.zero_le _
    | evaluate j => exact Nat.zero_le _
  have size (k : VerifierStack) : (c.stk k).length ≤ checkTapeBound word.length :=
    (StackRunSize.length_after_run SATWitnessVerificationTM.machine actual k).trans
      (Nat.add_le_add_right (startSize k) _)
  have clearing := @StackClearTM.run_clear VerifierStack VerifierAlphabet _ _ clearSlots
    (.prepare .query) (.evaluate .results) (inferInstanceAs (Fintype Bool)) c.stk (checkTapeBound word.length) size
  have erased := StackPhaseLink.embed_run clearPhase clear_injective (fun _ => rfl) (saved word bits)
    (StackClearTM.instructions (Γ := VerifierAlphabet) clearSlots) instructions (fun _ => rfl) clearing
  have clean : RunsIn (StackPhaseLink.image clearPhase (saved word bits) (StackClearTM.ready clearSlots 0 c.stk))
      ⟨some .startCounter,.clear false,saved word bits⟩ (clearSlots.length*(checkTapeBound word.length+1)+1) := by
    rw [← clear_exit word bits c]
    exact erased
  have counted := StackPhaseLink.embed_run counterPhase counter_injective (fun _ => rfl) (saved word bits)
    FixedWidthCounterTM.instructions instructions (fun _ => rfl) (FixedWidthCounterTM.run_counter bits)
  exact follow (follow (follow (follow (follow a b) cstep) clean) (one (enter_counter word bits))) counted

private theorem counter_next (word bits next : List Bool) (h : FixedWidthCounterTM.next bits = some next) :
    step (reachedCounter word bits) = some (ready word next) := by
  have tapes := StackPhaseLink.place_agrees counterPhase counter_injective (saved word bits) (saved word next)
    (FixedWidthCounterTM.final bits []).stk (fun k => by
      cases k <;> simp [counterPhase,counterSlot,FixedWidthCounterTM.final,FixedWidthCounterTM.config,h,
        StackPhaseLink.encodeTape,saved] <;> rfl) (fun k missing => by
      cases k with
      | archive b =>
        cases b with | false => rfl | true => exact False.elim (missing ⟨.digits,rfl⟩)
      | _ => rfl)
  unfold reachedCounter StackPhaseLink.image
  rw [tapes]
  simp [FixedWidthCounterTM.final,FixedWidthCounterTM.config,h,step,TM2.step,TM2.stepAux,instructions,counterPhase,
    ready,jump]

private def exhausted (word bits : List Bool) : Cfg :=
  done false (StackPhaseLink.place counterPhase (saved word bits) (FixedWidthCounterTM.final bits []).stk)

private theorem counter_overflow (word bits : List Bool) (h : FixedWidthCounterTM.next bits = none) :
    step (reachedCounter word bits) = some (exhausted word bits) := by
  let tapes := StackPhaseLink.place counterPhase (saved word bits) (FixedWidthCounterTM.final bits []).stk
  have answer : tapes .answer = [] :=
    StackPhaseLink.place_other counterPhase _ _ _ (by rintro ⟨i,e⟩; cases i <;> cases e)
  have halt : (FixedWidthCounterTM.final bits []).l = none := by simp [FixedWidthCounterTM.final,h,FixedWidthCounterTM.config]
  have status : (FixedWidthCounterTM.final bits []).var = none := by simp [FixedWidthCounterTM.final,h,FixedWidthCounterTM.config]
  unfold reachedCounter StackPhaseLink.image
  rw [halt,status]
  change some (TM2.stepAux (instructions .afterCounter) (.counter none) tapes) = some (done false tapes)
  simp [instructions,TM2.stepAux,counterPhase,finish,done,answer]

/-- A false verification clears every checker tape and advances to the
next fixed-width assignment on the same machine. -/
theorem run_round_next (word bits next : List Bool) (width : bits.length ≤ word.length)
    (c : SATWitnessVerificationTM.Cfg)
    (actual : Nonempty (EvalsToInTime SATWitnessVerificationTM.machine.step
      (SATWitnessVerificationTM.start word bits) (some c) (SATWitnessVerificationTM.timeBound word.length)))
    (stop : c.l = none) (out : c.stk (.evaluate .results) = [false]) (more : FixedWidthCounterTM.next bits = some next) :
    Nonempty (EvalsToInTime machine.step (ready word bits) (some (ready word next)) (cycleTime word.length)) := by
  exact widen (follow (through_counter word bits width c actual stop out) (one (counter_next word bits next more)))
    (clock_counter _ _ _ _ width)

/-- Overflow after a false verification means all assignments have been
visited, so the machine halts with the Boolean answer false. -/
theorem run_round_exhausted (word bits : List Bool) (width : bits.length ≤ word.length)
    (c : SATWitnessVerificationTM.Cfg)
    (actual : Nonempty (EvalsToInTime SATWitnessVerificationTM.machine.step
      (SATWitnessVerificationTM.start word bits) (some c) (SATWitnessVerificationTM.timeBound word.length)))
    (stop : c.l = none) (out : c.stk (.evaluate .results) = [false]) (last : FixedWidthCounterTM.next bits = none) :
    ∃ d : Cfg, Nonempty (EvalsToInTime machine.step (ready word bits) (some d) (cycleTime word.length)) ∧
      d.l = none ∧ d.stk .answer = [false] := by
  have h := follow (through_counter word bits width c actual stop out) (one (counter_overflow word bits last))
  exact ⟨_,widen h (clock_counter _ _ _ _ width),rfl,by simp [exhausted,done]⟩

end

end NPOracle.SATExhaustiveTM
