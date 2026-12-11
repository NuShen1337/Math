import Theoretical.Machines.SAT.SATReportTMModel
import Theoretical.Machines.SAT.SATReportFrameTM
import Theoretical.Machines.BitOracle.BitMachineComposeBridge

namespace NPOracle.SATReportTM

open Turing StateTransition SATQueryCertificate

noncomputable section

abbrev RunsIn (R : Generator) (a b : Cfg R) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime (machine R).step a (some b) n)

theorem one (R : Generator) {a b : Cfg R} (h : (machine R).step a = some b) : RunsIn R a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem follow (R : Generator) {a b c : Cfg R} {m n : Nat} (h : RunsIn R a b m) (g : RunsIn R b c n) :
    RunsIn R a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine R).step m n a b (some c) first next⟩

private theorem frame_inj (R : Generator) : Function.Injective (framePhase R).slot := by
  intro i j e
  change frameSlot R i = frameSlot R j at e
  cases i <;> cases j <;> first | rfl | cases e

private theorem output_inj (R : Generator) : Function.Injective (outputPhase R).slot :=
  fun _ _ => Sum.inl.inj

theorem update_count (R : Generator) (word coins answers : List Bool) (coinWidth calls old count : Nat) (votes : List Bool) :
    Function.update (bank R word coins answers coinWidth calls old votes) (copiesTape R) (List.replicate count ()) =
      bank R word coins answers coinWidth calls count votes := by
  funext k
  rcases k with (k | (k | (k | u)))
  · rw [Function.update_of_ne Sum.inl_ne_inr]; rfl
  · rw [Function.update_of_ne (by intro e; cases e)]; rfl
  · rw [Function.update_of_ne (by intro e; cases e)]; cases k <;> rfl
  · exact Function.update_self _ _ _

private theorem enter_frame (R : Generator) (word coins answers : List Bool) (coinWidth calls count : Nat)
    (votes : List Bool) :
    (machine R).step (ready R word coins answers coinWidth calls (count + 1) votes) =
      some (StackPhaseLink.image (framePhase R) (bank R word coins answers coinWidth calls count votes)
        (SATReportFrameTM.start word coins answers coinWidth calls)) := by
  let keep := bank R word coins answers coinWidth calls count votes
  have placed : StackPhaseLink.place (framePhase R) keep (SATReportFrameTM.start word coins answers coinWidth calls).stk =
      keep := by
    apply StackPhaseLink.place_agrees _ (frame_inj R)
    · intro k
      cases k <;> first | rfl | exact (cast_nil R.inputBool.symm).symm
    · exact fun _ _ => rfl
  exact congrArg (fun t => some (⟨some (.inl .readTrace),.inl none,t⟩ : Cfg R))
    ((update_count R word coins answers coinWidth calls (count + 1) count votes).trans placed.symm)
where
  cast_nil {α β : Type} (h : α = β) : cast (congrArg List h) ([] : List α) = [] := by cases h; rfl

private def withMachine (R : Generator) (t : Tapes R) (u : R.machine.Cfg) : Tapes R
  | .inl k => u.stk k
  | .inr k => t (.inr k)

private theorem output_bank (R : Generator) (t : Tapes R) (u : R.machine.Cfg) :
    StackPhaseLink.place (outputPhase R) t u.stk = withMachine R t u := by
  apply StackPhaseLink.place_agrees _ (output_inj R)
  · intro k; rfl
  · rintro (k | k) h
    · exact False.elim (h ⟨k,rfl⟩)
    · rfl

private abbrev inputCode (R : Generator) (bits : List Bool) := cast (congrArg List R.inputBool.symm) bits
private abbrev outputCode (R : Generator) (bit : Bool) := cast (congrArg List R.outputBool.symm) [bit]

private theorem enter_output (R : Generator) (word coins answers random trace code : List Bool)
    (count : Nat) (votes : List Bool) :
    let old := bank R word (random ++ coins) (trace ++ answers) random.length trace.length count votes
    let keep := bank R word coins answers random.length trace.length count votes
    (machine R).step (StackPhaseLink.image (framePhase R) old
      (SATReportFrameTM.final word coins answers code random.length trace.length)) =
      some (StackPhaseLink.image (outputPhase R) keep (initList R.machine (inputCode R code))) := by
  let old := bank R word (random ++ coins) (trace ++ answers) random.length trace.length count votes
  let keep := bank R word coins answers random.length trace.length count votes
  let loaded := initList R.machine (inputCode R code)
  let last := SATReportFrameTM.final word coins answers code random.length trace.length
  have view : StackPhaseLink.place (framePhase R) old last.stk = withMachine R keep loaded := by
    apply StackPhaseLink.place_agrees _ (frame_inj R)
    · intro k
      cases k <;> first | rfl | exact BitMachineCompose.init_at R.machine (inputCode R code)
    · intro k outside
      rcases k with (j | (k | k))
      · have ne : j ≠ R.machine.k₀ := by rintro rfl; exact outside ⟨.code,rfl⟩
        exact BitMachineCompose.init_else R.machine (inputCode R code) ne
      · cases k with
        | coins => exact False.elim (outside ⟨.coins,rfl⟩)
        | answers => exact False.elim (outside ⟨.answers,rfl⟩)
        | _ => rfl
      · rcases k with (k | u)
        · cases k <;> rfl
        · rfl
  exact congrArg (fun t => some (⟨some (.inr (.inl R.machine.main)),.inr (.inl R.machine.initialState),t⟩ : Cfg R))
    (view.trans (output_bank R keep loaded).symm)

private theorem cast_bit {α : Type} (h : α = Bool) (b : Bool) :
    cast (congrArg List h.symm) [b] = [cast h.symm b] := by cases h; rfl

private theorem collect (R : Generator) (word coins answers : List Bool) (coinWidth calls count : Nat)
    (votes : List Bool) (bit : Bool) :
    let keep := bank R word coins answers coinWidth calls count votes
    (machine R).step (StackPhaseLink.image (outputPhase R) keep (haltList R.machine (outputCode R bit))) =
      some (ready R word coins answers coinWidth calls count (bit :: votes)) := by
  let keep := bank R word coins answers coinWidth calls count votes
  let last := haltList R.machine (outputCode R bit)
  let t := withMachine R keep last
  have bitHere : t (.inl R.machine.k₁) = [cast R.outputBool.symm bit] :=
    (BitMachineCompose.halt_at R.machine (outputCode R bit)).trans (cast_bit R.outputBool bit)
  have pop : Function.update t (.inl R.machine.k₁) [] = keep := by
    funext k
    rcases k with (k | k)
    · by_cases e : k = R.machine.k₁
      · subst k; exact Function.update_self _ _ _
      · rw [Function.update_of_ne (fun h => e (Sum.inl.inj h))]
        exact BitMachineCompose.halt_else R.machine (outputCode R bit) e
    · rw [Function.update_of_ne Sum.inr_ne_inl]; rfl
  have push : Function.update keep (votesTape R) (bit :: votes) = bank R word coins answers coinWidth calls count (bit :: votes) := by
    funext k
    rcases k with (k | (k | (k | u)))
    · rw [Function.update_of_ne Sum.inl_ne_inr]; rfl
    · rw [Function.update_of_ne (by intro e; cases e)]; rfl
    · cases k <;> first | exact Function.update_self _ _ _ | rw [Function.update_of_ne (by intro e; cases e)]; rfl
    · rw [Function.update_of_ne (by intro e; cases e)]; rfl
  change TM2.step (instructions R) (StackPhaseLink.image (outputPhase R) keep last) =
    some (ready R word coins answers coinWidth calls count (bit :: votes))
  unfold StackPhaseLink.image
  rw [output_bank]
  change some (TM2.stepAux (instructions R (.inr (.inr (.inr (true,false))))) (.inr (.inl R.machine.initialState)) t) = _
  simp only [instructions, TM2.stepAux, bitHere, List.tail_cons, List.head?_cons, Option.map_some, cast_cast, pop]
  exact congrArg (fun s => some (⟨some (next R),.inl none,s⟩ : Cfg R)) push

theorem run_vote (R : Generator) (word coins answers random trace : List Bool) (count : Nat) (votes : List Bool)
    (bit : Bool) (value : R.generate (frame (frame word random) trace) = [bit]) :
    RunsIn R (ready R word (random ++ coins) (trace ++ answers) random.length trace.length (count + 1) votes)
      (ready R word coins answers random.length trace.length count (bit :: votes))
      (stepTime R word.length random.length trace.length) := by
  let code := frame (frame word random) trace
  let old := bank R word (random ++ coins) (trace ++ answers) random.length trace.length count votes
  let keep := bank R word coins answers random.length trace.length count votes
  have startFrame := one R (enter_frame R word (random ++ coins) (trace ++ answers) random.length trace.length count votes)
  have frameRun := StackPhaseLink.embed_run (framePhase R) (frame_inj R) (fun _ => rfl) old
    SATReportFrameTM.instructions (instructions R) (fun _ => rfl)
    (SATReportFrameTM.run_frame word coins answers random trace)
  have startOut := one R (enter_output R word coins answers random trace code count votes)
  have rwOut := R.runs code
  rw [show R.generate code = [bit] from value] at rwOut
  have outputRun := StackPhaseLink.embed_run (outputPhase R) (output_inj R) (fun _ => rfl) keep
    R.machine.m (instructions R) (fun _ => rfl) rwOut
  have done := one R (collect R word coins answers random.length trace.length count votes bit)
  have run := follow R (follow R (follow R (follow R startFrame frameRun) startOut) outputRun) done
  have len : code.length = 4 * word.length + 2 * random.length + trace.length + 3 := by
    simp [code, frame, ThresholdEncoding.unary]; omega
  have clock : 1 + SATReportFrameTM.timeBound word.length random.length trace.length + 1 +
      R.clock.eval code.length + 1 = stepTime R word.length random.length trace.length := by
    rw [len]; unfold stepTime; omega
  rw [clock] at run
  exact run

end

end NPOracle.SATReportTM
