import Theoretical.Machines.SAT.SATClaimRowTMModel
import Theoretical.Machines.SAT.SATClaimStepTM
import Theoretical.Machines.Core.StackSnapshotTM
import Theoretical.Hierarchy.Advice.AdaptiveSATOccurrenceTime

namespace NPOracle.SATClaimRowTM

open Turing StateTransition SATQueryCertificate

noncomputable section

abbrev RunsIn (G : Generator) (a b : Cfg G) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime (machine G).step a (some b) n)

theorem one (G : Generator) {a b : Cfg G} (h : (machine G).step a = some b) : RunsIn G a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem follow (G : Generator) {a b c : Cfg G} {m n : Nat} (h : RunsIn G a b m) (g : RunsIn G b c n) :
    RunsIn G a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine G).step m n a b (some c) first next⟩

private theorem copy_inj (G : Generator) (bad : Bool) : Function.Injective (copyPhase G bad).slot := by
  intro i j e
  change copySlot G i = copySlot G j at e
  cases i with
  | source a | scratch a | target a =>
    cases j with
    | source b | scratch b | target b =>
      cases a <;> cases b <;> first | rfl | cases e

private theorem claim_inj (G : Generator) (bad : Bool) : Function.Injective (claimPhase G bad).slot :=
  fun _ _ => Sum.inl.inj

private def copyStart (word tape : List Bool) : StackSnapshotTM.Cfg slots Bits :=
  StackSnapshotTM.ready slots (0,false) (source word tape) (fun _ => []) (fun _ => [])

private def copyEnd (word tape : List Bool) : StackSnapshotTM.Cfg slots Bits :=
  StackSnapshotTM.config slots none (source word tape) (fun _ => [])
    (StackSnapshotTM.targets slots (source word tape) (fun _ => []))

private theorem begin_copy (G : Generator) (word tape trace witnesses before : List Bool) (width : Nat)
    (claim bad : Bool) :
    (machine G).step (ready G word tape (claim :: trace) witnesses before width bad) =
      some (StackPhaseLink.image (copyPhase G bad) (bank G word tape (claim :: trace) witnesses before width [])
        (copyStart word tape)) := by
  let initial := bank G word tape (claim :: trace) witnesses before width []
  have same : StackPhaseLink.place (copyPhase G bad) initial (copyStart word tape).stk = initial := by
    apply StackPhaseLink.place_agrees _ (copy_inj G bad)
    · intro k
      cases k with
      | source k | scratch k => rfl
      | target k =>
        cases k with
        | true => rfl
        | false =>
          change [] = cast (congrArg List G.inputBool.symm) []
          exact (cast_nil G.inputBool.symm).symm
    · exact fun _ _ => rfl
  exact congrArg (fun t => some (⟨some (.inl (bad,0,false)),.inl none,t⟩ : Cfg G)) same.symm
where
  cast_nil {α β : Type} (h : α = β) : cast (congrArg List h) ([] : List α) = [] := by cases h; rfl

private theorem enter_claim (G : Generator) (word tape trace witnesses before : List Bool) (width : Nat) (bad : Bool) :
    let saved := bank G word tape trace witnesses before width []
    (machine G).step (StackPhaseLink.image (copyPhase G bad) saved (copyEnd word tape)) =
      some (StackPhaseLink.image (claimPhase G bad) saved (SATClaimStepTM.start G word tape trace witnesses before width)) := by
  let saved := bank G word tape trace witnesses before width []
  let loaded := StackPhaseLink.place (copyPhase G bad) saved (copyEnd word tape).stk
  have get (k : StackSnapshotTM.Stack Bool) :=
    StackPhaseLink.place_here (copyPhase G bad) (copy_inj G bad) saved (copyEnd word tape).stk k
  have wordHere : loaded (.inl (.inl (SATClaimStepTM.wordTape G))) = SATClaimStepTM.wordCode G word := by
    have h := get (.target false)
    change loaded (.inl (.inl (SATClaimStepTM.wordTape G))) =
      SATClaimStepTM.wordCode G (StackSnapshotTM.targets slots (source word tape) (fun _ => []) false) at h
    simpa only [StackSnapshotTM.targets, slots, List.mem_cons, true_or, ite_true, source, List.append_nil] using h
  have coinHere : loaded (.inl (.inl (SATClaimStepTM.coinTape G))) = tape := by
    have h := get (.target true)
    change loaded (.inl (.inl (SATClaimStepTM.coinTape G))) =
      StackSnapshotTM.targets slots (source word tape) (fun _ => []) true at h
    simpa [StackSnapshotTM.targets, slots, source] using h
  have untouched {k : SATClaimStepTM.Stack G}
      (w : k ≠ .inl (SATClaimStepTM.wordTape G)) (t : k ≠ .inl (SATClaimStepTM.coinTape G)) :
      loaded (.inl k) = saved (.inl k) := by
    apply StackPhaseLink.place_other
    rintro ⟨j, e⟩
    cases j with
    | source _ | scratch _ => cases e
    | target j =>
      cases j with
      | false => exact w (Sum.inl.inj e).symm
      | true => exact t (Sum.inl.inj e).symm
  have tapes : StackPhaseLink.place (claimPhase G bad) saved
      (SATClaimStepTM.start G word tape trace witnesses before width).stk = loaded := by
    rw [SATClaimStepTM.start_tapes]
    apply StackPhaseLink.place_agrees _ (claim_inj G bad)
    · intro k
      change loaded (.inl k) = SATClaimStepTM.bank G word tape trace witnesses before.reverse [] [] width k
      by_cases w : k = .inl (SATClaimStepTM.wordTape G)
      · subst k
        exact wordHere.trans (BitMachineCompose.init_at G.machine (SATClaimStepTM.wordCode G word)).symm
      by_cases t : k = .inl (SATClaimStepTM.coinTape G)
      · subst k
        exact coinHere
      rw [untouched w t]
      rcases k with ((((j | k) | u) | (k | u)) | (k | u))
      · have ne : j ≠ G.machine.k₀ := by rintro rfl; exact w rfl
        exact (BitMachineCompose.init_else G.machine (SATClaimStepTM.wordCode G word) ne).symm
      · cases k with
        | inl k => cases k <;> rfl
        | inr _ => rfl
      · rfl
      · cases k <;> first | rfl | exact False.elim (t rfl)
      · rfl
      · cases k <;> rfl
      · rfl
    · intro k outside
      rcases k with (k | ⟨b,j⟩)
      · exact False.elim (outside ⟨k, rfl⟩)
      · cases b
        · exact get (.source j)
        · exact get (.scratch j)
  exact congrArg (fun t => some (⟨some ((claimPhase G bad).label (SATClaimStepTM.machine G).main),
    (claimPhase G bad).save (SATClaimStepTM.machine G).initialState, t⟩ : Cfg G)) tapes.symm

private theorem update_result (G : Generator) (word tape trace witnesses before : List Bool) (width : Nat)
    (old new : List Bool) :
    Function.update (bank G word tape trace witnesses before width old) (answerTape G) new =
      bank G word tape trace witnesses before width new := by
  funext k
  rcases k with ((((k | u) | k) | k) | k)
  · rw [Function.update_of_ne (by intro h; cases h)]
    rfl
  · exact Function.update_self _ _ _
  · rw [Function.update_of_ne (by intro h; cases h)]
    rfl
  · rw [Function.update_of_ne (by intro h; cases h)]
    cases k with
    | inl k => cases k <;> rfl
    | inr _ => rfl
  · rw [Function.update_of_ne Sum.inr_ne_inl]
    rcases k with ⟨b,k⟩
    cases b <;> rfl

private theorem collect (G : Generator) (word tape trace witnesses before : List Bool) (width : Nat)
    (bad failed : Bool) (saved : Tapes G) (archive : ∀ k, saved (.inr k) =
      bank G word tape trace witnesses before width [] (.inr k)) :
    (machine G).step (StackPhaseLink.image (claimPhase G bad) saved
      (SATClaimStepTM.final G trace witnesses before width failed)) =
      some (ready G word tape trace witnesses before width (bad || failed)) := by
  let last := bank G word tape trace witnesses before width [failed]
  have placed : StackPhaseLink.place (claimPhase G bad) saved
      (SATClaimStepTM.final G trace witnesses before width failed).stk = last := by
    apply StackPhaseLink.place_agrees _ (claim_inj G bad)
    · intro k
      rcases k with (((k | u) | k) | (k | u))
      · rfl
      · rfl
      · rfl
      · cases k <;> rfl
      · rfl
    · intro k h
      rcases k with (k | ⟨b,k⟩)
      · exact False.elim (h ⟨k,rfl⟩)
      · rw [archive]
        cases b <;> rfl
  change TM2.step (instructions G) (StackPhaseLink.image (claimPhase G bad) saved
    (SATClaimStepTM.final G trace witnesses before width failed)) = _
  unfold StackPhaseLink.image
  rw [placed]
  exact congrArg (fun t => some (⟨some (.inr (.inr (.next (bad || failed)))), .inr (.inr (bad || failed)), t⟩ : Cfg G))
    (update_result G word tape trace witnesses before width [failed] [])

theorem finish (G : Generator) (word tape witnesses before : List Bool) (width : Nat) (bad : Bool) :
    (machine G).step (ready G word tape [] witnesses before width bad) =
      some (final G word tape before witnesses width bad) :=
  congrArg (fun t => some (⟨none,.inl none,t⟩ : Cfg G)) (update_result G word tape [] witnesses before width [] [bad])

/-- Advance the actual row machine by one coordinate. The previous flag
is carried by the finite control. Both input words are copied back to
the verifier's work tapes, so the next coordinate uses the same tape. -/
theorem run_step (G : Generator) (word tape trace witnesses before : List Bool) (claim bad : Bool)
    {calls width : Nat} (bound : before.length ≤ calls) (a : Transcript width)
    (fits : (G.query (frame word tape) before).length ≤ width) :
    RunsIn G (ready G word tape (claim :: trace) (List.ofFn a ++ witnesses) before width bad)
      (ready G word tape trace witnesses (before ++ [claim]) width
        (bad || (claim && !((RawSATBatch.paddedCircuit width (G.query (frame word tape) before)).eval a))))
      (stepTime G word.length tape.length calls width) := by
  let saved := bank G word tape (claim :: trace) (List.ofFn a ++ witnesses) before width []
  let failed := claim && !((RawSATBatch.paddedCircuit width (G.query (frame word tape) before)).eval a)
  have hlen : ∀ k, (source word tape k).length ≤ word.length + tape.length := by
    intro k
    cases k <;> simp [source]
  have cp := StackSnapshotTM.run_snapshot (Γ := Bits) slots (by decide) false true (source word tape)
    (fun _ => []) (word.length + tape.length) hlen
  have copy : RunsIn G (StackPhaseLink.image (copyPhase G bad) saved (copyStart word tape))
      (StackPhaseLink.image (copyPhase G bad) saved (copyEnd word tape)) (copyTime word.length tape.length) :=
    StackPhaseLink.embed_run (copyPhase G bad) (copy_inj G bad) (fun _ => rfl) saved
      (StackSnapshotTM.instructions slots) (instructions G) (fun _ => rfl) cp
  have check := StackPhaseLink.embed_run (claimPhase G bad) (claim_inj G bad) (fun _ => rfl) saved
    (SATClaimStepTM.instructions G) (instructions G) (fun _ => rfl)
    (SATClaimStepTM.run_claim G word tape trace witnesses before claim a fits)
  have pre := follow G (one G (begin_copy G word tape trace (List.ofFn a ++ witnesses) before width claim bad)) copy
  have mid := follow G (one G (enter_claim G word tape (claim :: trace) (List.ofFn a ++ witnesses) before width bad)) check
  have last := one G (collect G word tape trace witnesses (before ++ [claim]) width bad failed saved
    (by rintro ⟨b,k⟩; cases b <;> rfl))
  obtain ⟨full⟩ := follow G (follow G pre mid) last
  refine ⟨⟨full.toEvalsTo, full.steps_le_m.trans ?_⟩⟩
  have mono := AdaptiveSATBlocks.time_mono_history G word.length tape.length width bound
  unfold stepTime SATClaimStepTM.timeBound SATTraceCursorTM.timeBound
  omega

end

end NPOracle.SATClaimRowTM
