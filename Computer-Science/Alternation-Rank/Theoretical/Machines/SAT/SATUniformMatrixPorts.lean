import Theoretical.Machines.SAT.SATUniformMatrixTMModel
import Theoretical.Machines.SAT.SATBlockDecision
import Theoretical.Machines.Core.UnaryScheduleTM

namespace NPOracle.SATUniformMatrixTM

open Turing SATQueryCertificate AdaptiveSATBlocks Polynomial

noncomputable section

variable (G R : Generator) (coins calls : Polynomial Nat) (s : Layout) (word first second third : List Bool)

set_option maxHeartbeats 800000 in
private theorem counter_inj : Function.Injective (counter G R) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | cases e

theorem prepare_inj : Function.Injective (preparePhase G R coins calls).slot := by
  have distinct (i : Fin 11) : report G R .word ≠ counter G R i := by
    intro e; fin_cases i <;> cases e
  intro a b h
  change route G R a = route G R b at h
  unfold route at h
  split at h <;> split at h
  · rfl
  · exact False.elim (distinct _ (Sum.inl.inj h))
  · cases h
  · exact False.elim (distinct _ (Sum.inl.inj h).symm)
  · exact congrArg _ (congrArg _ (counter_inj G R (Sum.inl.inj h)))
  · cases h
  · cases h
  · cases h
  · exact Sum.inr.inj h

def front := SATSelectBundleTM.start [] [] ⟨first,[],second,s.tapeSize,s.slots,s.slots * s.witness⟩

theorem front_at (j : SATSelectBundleTM.Stack) :
    (SATBlockMatrixTM.start G R s word first second third).stk (.inl ((SATTableMatrixTM.selectPhase G R).slot j)) =
      StackPhaseLink.encodeTape (SATTableMatrixTM.selectPhase G R) j ((front s first second).stk j) :=
  StackPhaseLink.place_here (SATTableMatrixTM.selectPhase G R) (SATTableMatrixTM.select_inj G R)
    (SATTableMatrixTM.saved G R s word [] third) (front s first second).stk j

theorem back_at (k : SATTableMatrixTM.Stack G R)
    (no : ¬ ∃ j, (SATTableMatrixTM.selectPhase G R).slot j = k) :
    (SATBlockMatrixTM.start G R s word first second third).stk (.inl k) =
      SATTableMatrixTM.saved G R s word [] third k :=
  StackPhaseLink.place_other (SATTableMatrixTM.selectPhase G R) (SATTableMatrixTM.saved G R s word [] third)
    (front s first second).stk k no

theorem scan_at (k : SATClaimScanTM.Stack G) :
    SATTableMatrixTM.saved G R s word [] third (.inl (.inl (.inl (.inr (.inl k))))) =
      SATClaimScanTM.bank G [] [] s.witness [] [] (SATRowFeedTM.stream [] [] 0 0 0) k :=
  congrFun (SATClaimScanTM.start_bank G [] [] [] [] 0 0 0 s.witness) k

local macro "not_selected" : tactic =>
  `(tactic| (rintro ⟨j,e⟩; change SATTableMatrixTM.route _ _ j = _ at e;
             unfold SATTableMatrixTM.route at e;
             split at e <;> cases e))

theorem word_at :
    (SATBlockMatrixTM.start G R s word first second third).stk (report G R .word) = word := by
  exact back_at G R s word first second third (.inl (.inl (.inl (.inl (SATMatrixCopyTM.reportSlot R .word)))))
    (by not_selected)

def dimension : Fin 11 → Nat
  | 0 => s.tapeSize
  | 1 => s.shifts * s.slots
  | 2 => s.shifts
  | 3 => s.slots
  | 4 => s.tapeSize
  | 5 => s.slots
  | 6 => s.slots * s.witness
  | 7 => s.coins
  | 8 => s.calls
  | 9 => s.copies
  | _ => s.witness

theorem size_eval (i : Fin 11) :
    (sizes G coins calls i).eval word.length = dimension (uniformLayout G coins calls word.length) i := by
  fin_cases i <;> simp [sizes,dimension,uniformLayout,Layout.tapeSize,Layout.slots,Layout.shifts,
    Layout.copies,Layout.half,eval_comp]

theorem counter_at (i : Fin 11) :
    (SATBlockMatrixTM.start G R s word first second third).stk (counter G R i) =
      StackPhaseLink.encodeTape (preparePhase G R coins calls) (.inr (.inr i))
        (List.replicate (dimension s i) ()) := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · exact front_at G R s word first second third (.inl (.shift,.width))
  · exact front_at G R s word first second third (.inl (.trace,.width))
  · exact front_at G R s word first second third (.inl (.yes,.width))
  · exact back_at G R s word first second third (.inl (.inl (.inl (.inl (SATMatrixCopyTM.reportSlot R .coinWidth)))))
      (by not_selected)
  · exact back_at G R s word first second third (.inl (.inl (.inl (.inl (SATMatrixCopyTM.reportSlot R .calls)))))
      (by not_selected)
  · exact back_at G R s word first second third (.inl (.inl (.inl (.inl (SATMatrixCopyTM.reportSlot R .copies)))))
      (by not_selected)
  · let k : SATClaimScanTM.Stack G := .inl (.inl (.inr (.inl .width)))
    exact (back_at G R s word first second third (.inl (.inl (.inl (.inr (.inl k)))))
      (by unfold k; not_selected)).trans (scan_at G R s word third k)

end

end NPOracle.SATUniformMatrixTM
