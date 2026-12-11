import Theoretical.Machines.SAT.SATTableMatrixTMModel
import Theoretical.Machines.SAT.SATMatrixCopyTM
import Theoretical.Machines.SAT.SATSelectBundleTM

namespace NPOracle.SATTableMatrixTM

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks

noncomputable section

theorem select_inj (G R : Generator) : Function.Injective (selectPhase G R).slot := by
  intro a b e
  change route G R a = route G R b at e
  unfold route at e
  split at e <;> split at e <;> first | rfl | cases e <;> rfl

theorem core_inj (G R : Generator) : Function.Injective (corePhase G R).slot := fun _ _ => Sum.inl.inj

private theorem scan_entry (G R : Generator) (s : Layout) (word coins trace yes mask candidate : List Bool)
    (k : SATClaimScanTM.Stack G) :
    (SATMatrixCopyTM.start G R s word coins trace yes mask candidate).stk
      (.inl (.inl (.inr (.inl k)))) =
    SATClaimScanTM.bank G [] yes s.witness [] [] (SATRowFeedTM.stream [] [] 0 0 0) k :=
  congrFun (SATClaimScanTM.start_bank G [] [] [] yes 0 0 0 s.witness) k

private theorem unchanged (G R : Generator) (s : Layout) (word coins trace yes mask candidate : List Bool)
    (k : SATMatrixCopyTM.Stack G R) (outside : ¬ ∃ j, (selectPhase G R).slot j = .inl k) :
    saved G R s word mask candidate (.inl k) =
      (SATMatrixCopyTM.start G R s word coins trace yes mask candidate).stk k := by
  rcases k with (((a | (b | u)) | c) | d)
  · rcases a with (k | (k | k))
    · rfl
    · cases k with
      | coins => exact False.elim (outside ⟨.inr (some .output),rfl⟩)
      | answers => exact False.elim (outside ⟨.inl (.trace,.output),rfl⟩)
      | _ => rfl
    · rcases k with (k|u)
      · cases k <;> rfl
      · rfl
  · refine (scan_entry G R s word [] [] [] mask candidate b).trans
      (Eq.trans ?_ (scan_entry G R s word coins trace yes mask candidate b).symm)
    rcases b with ((k | ⟨a,b⟩) | k)
    · rcases k with (((k | u) | k) | (k | u))
      · rfl
      · rfl
      · rfl
      · cases k with
        | witnesses => exact False.elim (outside ⟨.inl (.yes,.output),rfl⟩)
        | _ => rfl
      · rfl
    · cases a <;> cases b <;> rfl
    · cases k <;> rfl
  · rfl
  · cases c <;> rfl
  · cases d <;> rfl

def afterSelect (G R : Generator) (s : Layout) (word mask candidate : List Bool)
    (c : SATSelectBundleTM.Cfg) :=
  StackPhaseLink.place (selectPhase G R) (saved G R s word mask candidate) c.stk

theorem handoff (G R : Generator) (s : Layout) (word coins trace yes mask candidate : List Bool)
    (c : SATSelectBundleTM.Cfg) (halt : c.l = none) (x : c.stk (.inr (some .output)) = coins)
    (y : c.stk (.inl (.trace,.output)) = trace) (z : c.stk (.inl (.yes,.output)) = yes) :
    (machine G R).step (StackPhaseLink.image (selectPhase G R) (saved G R s word mask candidate) c) =
      some (StackPhaseLink.image (corePhase G R) (afterSelect G R s word mask candidate c)
        (SATMatrixCopyTM.start G R s word coins trace yes mask candidate)) := by
  let t := saved G R s word mask candidate
  let work := afterSelect G R s word mask candidate c
  let a := SATMatrixCopyTM.start G R s word coins trace yes mask candidate
  have equal : StackPhaseLink.place (corePhase G R) work a.stk = work := by
    apply StackPhaseLink.place_agrees _ (core_inj G R)
    · intro k
      change work (.inl k) = a.stk k
      by_cases hit : ∃ j, (selectPhase G R).slot j = .inl k
      · obtain ⟨j,h⟩ := hit
        have addr := StackPhaseLink.place_here (selectPhase G R) (select_inj G R) t c.stk j
        change route G R j = .inl k at h
        unfold route at h
        split at h
        · cases h; exact addr.trans x
        · cases h; exact addr.trans y
        · cases h
          exact addr.trans (z.trans (scan_entry G R s word coins trace yes mask candidate
            (.inl (.inl (.inr (.inl .witnesses))))).symm)
        · cases h
      · exact (StackPhaseLink.place_other (selectPhase G R) t c.stk (.inl k) hit).trans
          (unchanged G R s word coins trace yes mask candidate k hit)
    · exact fun _ _ => rfl
  change TM2.step (instructions G R) (StackPhaseLink.image (selectPhase G R) t c) =
    some (StackPhaseLink.image (corePhase G R) work a)
  unfold StackPhaseLink.image
  rw [halt, equal]
  rfl

end

end NPOracle.SATTableMatrixTM
