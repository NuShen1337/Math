import Theoretical.Machines.SAT.SATUniformMatrixPorts

namespace NPOracle.SATUniformMatrixTM

open Turing SATQueryCertificate AdaptiveSATBlocks Polynomial

noncomputable section

variable (G R : Generator) (coins calls : Polynomial Nat) (s : Layout) (word first second third : List Bool)

private def Free (k : SATBlockMatrixTM.Stack G R) : Prop := ¬ ∃ j, route G R j = .inl k

private theorem front_seed (j : SATSelectBundleTM.Stack)
    (free : Free G R (.inl ((SATTableMatrixTM.selectPhase G R).slot j))) :
    (SATBlockMatrixTM.start G R s word first second third).stk (.inl ((SATTableMatrixTM.selectPhase G R).slot j)) =
      seed G R first second third (.inl (.inl ((SATTableMatrixTM.selectPhase G R).slot j))) := by
  rw [front_at]
  rcases j with (⟨p,k⟩ | _ | u)
  · cases p with
    | shift => cases k <;> first | rfl | exact False.elim (free ⟨.inr (.inr 4),rfl⟩)
    | trace => cases k <;> first | rfl | exact False.elim (free ⟨.inr (.inr 5),rfl⟩)
    | yes => cases k <;> first | rfl | exact False.elim (free ⟨.inr (.inr 6),rfl⟩)
  · rfl
  · cases u <;> rfl

private theorem scan_seed (k : SATClaimScanTM.Stack G)
    (free : Free G R (.inl (.inl (.inl (.inl (.inr (.inl k))))))) :
    SATTableMatrixTM.saved G R s word [] third (.inl (.inl (.inl (.inr (.inl k))))) = [] := by
  rw [scan_at]
  rcases k with ((k | ⟨a,b⟩) | k)
  · rcases k with (((k | u) | k) | (k | u))
    · rfl
    · rfl
    · rfl
    · cases k <;> first | rfl | exact False.elim (free ⟨.inr (.inr 10),rfl⟩)
    · rfl
  · cases a <;> cases b <;> rfl
  · cases k <;> rfl

private theorem refute_seed (k : SATRefuteTM.Stack G) :
    SATTableMatrixTM.saved G R s word [] third (.inl (.inl (.inr (.inl k)))) =
      seed G R first second third (.inl (.inl (.inl (.inl (.inr (.inl k)))))) := by
  have eq := congrFun (SATMatrixCopyTM.refute_bank G SATMatrixCopyTM.empty [] third) k
  refine eq.trans ?_
  rcases k with (k | (k | u))
  · rcases k with (((k | (k | u)) | u) | k)
    · have empty : SATClaimStepTM.wordCode G [] = [] := by
        unfold SATClaimStepTM.wordCode
        generalize G.inputBool.symm = e
        exact (show ∀ (A : Type) (h : Bool = A), cast (congrArg List h) [] = [] from
          fun A h => by cases h; rfl) _ e
      change (initList G.machine (SATClaimStepTM.wordCode G [])).stk k = []
      rw [empty]
      exact BitMachineCompose.init_empty G.machine k
    · cases k <;> rfl
    · rfl
    · rfl
    · rcases k with (k | u)
      · cases k <;> rfl
      · rfl
  · cases k <;> rfl
  · rfl

private theorem back_seed (k : SATTableMatrixTM.Stack G R) (free : Free G R (.inl k))
    (outside : ¬ ∃ j, (SATTableMatrixTM.selectPhase G R).slot j = k) :
    SATTableMatrixTM.saved G R s word [] third k = seed G R first second third (.inl (.inl k)) := by
  rcases k with (((a | (b | u)) | d) | e)
  · rcases a with (k | (k | u))
    · rcases k with (k | (k | (k|u)))
      · rfl
      · cases k with
        | word => exact False.elim (free ⟨.inl false,rfl⟩)
        | coinWidth => exact False.elim (free ⟨.inr (.inr 7),rfl⟩)
        | calls => exact False.elim (free ⟨.inr (.inr 8),rfl⟩)
        | _ => rfl
      · cases k <;> rfl
      · exact False.elim (free ⟨.inr (.inr 9),rfl⟩)
    · exact scan_seed G R s word third k free
    · rfl
  · exact refute_seed G R s word first second third b
  · rfl
  · cases d <;> rfl
  · rcases e with (⟨p,k⟩|u)
    · cases p <;> cases k <;> first | rfl | exact False.elim (outside ⟨.inl (.shift,.source),rfl⟩) |
        exact False.elim (outside ⟨.inl (.yes,.source),rfl⟩)
    · rfl

private theorem free_seed (k : SATBlockMatrixTM.Stack G R) (free : Free G R k) :
    (SATBlockMatrixTM.start G R s word first second third).stk k = seed G R first second third (.inl k) := by
  rcases k with (k|⟨p,k⟩)
  · by_cases h : ∃ j, (SATTableMatrixTM.selectPhase G R).slot j = k
    · obtain ⟨j,rfl⟩ := h
      exact front_seed G R s word first second third j free
    · rw [back_at G R s word first second third k h]
      exact back_seed G R s word first second third k free h
  · cases k with
    | width =>
      cases p with
      | random => exact False.elim (free ⟨.inr (.inr 0),rfl⟩)
      | traces => exact False.elim (free ⟨.inr (.inr 1),rfl⟩)
      | choice => exact False.elim (free ⟨.inr (.inr 2),rfl⟩)
      | mask => exact False.elim (free ⟨.inr (.inr 3),rfl⟩)
    | _ => rfl

def loaded :=
  StackPhaseLink.place (preparePhase G R coins calls) (seed G R first second third)
    (UnaryScheduleTM.final (sizes G coins calls) word).stk

theorem core_inj : Function.Injective (corePhase G R coins calls).slot := fun _ _ => Sum.inl.inj

private theorem loaded_at (k : SATBlockMatrixTM.Stack G R) :
    loaded G R coins calls word first second third (.inl k) =
      (SATBlockMatrixTM.start G R (uniformLayout G coins calls word.length) word first second third).stk k := by
  let p := preparePhase G R coins calls
  let t := seed G R first second third
  let b := UnaryScheduleTM.final (sizes G coins calls) word
  let layout := uniformLayout G coins calls word.length
  by_cases hit : ∃ i, p.slot i = .inl k
  · obtain ⟨i,h⟩ := hit
    have seen := StackPhaseLink.place_here p (prepare_inj G R coins calls) t b.stk i
    change route G R i = .inl k at h
    rcases i with (f | (j|i))
    · cases f
      · change Sum.inl (report G R .word) = _ at h
        cases h
        exact seen.trans (word_at G R layout word first second third).symm
      · cases h
    · cases h
    · change Sum.inl (counter G R i) = _ at h
      cases h
      have result := counter_at G R coins calls layout word first second third i
      rw [← size_eval G coins calls word i] at result
      exact seen.trans result.symm
  · exact (StackPhaseLink.place_other p t b.stk (.inl k) hit).trans
      (free_seed G R layout word first second third k hit).symm

theorem handoff :
    let layout := uniformLayout G coins calls word.length
    (machine G R coins calls).step
      (StackPhaseLink.image (preparePhase G R coins calls) (seed G R first second third)
        (UnaryScheduleTM.final (sizes G coins calls) word)) =
      some (StackPhaseLink.image (corePhase G R coins calls) (loaded G R coins calls word first second third)
        (SATBlockMatrixTM.start G R layout word first second third)) := by
  let t := loaded G R coins calls word first second third
  let a := SATBlockMatrixTM.start G R (uniformLayout G coins calls word.length) word first second third
  have same : StackPhaseLink.place (corePhase G R coins calls) t a.stk = t := by
    apply StackPhaseLink.place_agrees _ (core_inj G R coins calls)
    · exact loaded_at G R coins calls word first second third
    · exact fun _ _ => rfl
  exact congrArg (fun u => some (⟨some (.inr (.inl (Core G R).main)),.inr (Core G R).initialState,u⟩ :
    Cfg G R coins calls)) same.symm

end

end NPOracle.SATUniformMatrixTM
