import Theoretical.Machines.SAT.SATBlockMatrixTMModel
import Theoretical.Machines.SAT.SATTableMatrixTM

namespace NPOracle.SATBlockMatrixTM

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks

noncomputable section

variable (G R : Generator) (s : Layout) (word first : List Bool)

private def prep (x : Fields) :=
  SATSelectBundleTM.start (x .choice) (x .random)
    ⟨first,x .traces,x .witnesses,s.tapeSize,s.slots,s.slots * s.witness⟩

private def back (x : Fields) := SATTableMatrixTM.saved G R s word (x .mask) (x .candidate)

private theorem front_at (x : Fields) (k : SATSelectBundleTM.Stack) :
    (table G R s word first x).stk ((SATTableMatrixTM.selectPhase G R).slot k) =
      StackPhaseLink.encodeTape (SATTableMatrixTM.selectPhase G R) k ((prep s first x).stk k) :=
  StackPhaseLink.place_here _ (SATTableMatrixTM.select_inj G R) (back G R s word x) (prep s first x).stk k

private theorem back_at (x : Fields) (k : SATTableMatrixTM.Stack G R)
    (no : ¬ ∃ j, (SATTableMatrixTM.selectPhase G R).slot j = k) :
    (table G R s word first x).stk k = back G R s word x k :=
  StackPhaseLink.place_other _ (back G R s word x) (prep s first x).stk k no

private abbrev branch (k : SATRefuteTM.Stack G) : SATTableMatrixTM.Stack G R :=
  .inl (.inl (.inr (.inl k)))

private theorem refute_at (x : Fields) (k : SATRefuteTM.Stack G) :
    back G R s word x (branch G R k) = SATMatrixCopyTM.refuteTapes G SATMatrixCopyTM.empty (x .mask) (x .candidate) k :=
  congrFun (SATMatrixCopyTM.refute_bank G SATMatrixCopyTM.empty (x .mask) (x .candidate)) k

private theorem outside_front (k : SATRefuteTM.Stack G) :
    ¬ ∃ j, (SATTableMatrixTM.selectPhase G R).slot j = branch G R k := by
  rintro ⟨j,e⟩
  change SATTableMatrixTM.route G R j = _ at e
  unfold SATTableMatrixTM.route at e
  split at e <;> cases e

theorem at_port (x : Fields) (f : Field) :
    (table G R s word first x).stk (port G R f) = cast (congrArg List (binary G R f).symm) (x f) := by
  cases f with
  | random => exact front_at G R s word first x (.inr (some .tape))
  | traces => exact front_at G R s word first x (.inl (.trace,.source))
  | witnesses => exact front_at G R s word first x (.inl (.yes,.source))
  | choice => exact front_at G R s word first x (.inr none)
  | mask =>
    exact (back_at G R s word first x _ (outside_front G R (.inr (.inr ())))).trans
      (refute_at G R s word x (.inr (.inr ())))
  | candidate =>
    exact (back_at G R s word first x _ (outside_front G R (.inl (SATClaimStepTM.witnessTape G)))).trans
      (refute_at G R s word x (.inl (SATClaimStepTM.witnessTape G)))

private theorem keep_front (x y : Fields) (j : SATSelectBundleTM.Stack)
    (no : ¬ ∃ f, port G R f = (SATTableMatrixTM.selectPhase G R).slot j) :
    (prep s first x).stk j = (prep s first y).stk j := by
  rcases j with (⟨p,k⟩ | _ | u)
  · cases p with
    | shift => rfl
    | trace => cases k <;> first | rfl | exact False.elim (no ⟨.traces,rfl⟩)
    | yes => cases k <;> first | rfl | exact False.elim (no ⟨.witnesses,rfl⟩)
  · exact False.elim (no ⟨.choice,rfl⟩)
  · cases u <;> first | rfl | exact False.elim (no ⟨.random,rfl⟩)

private theorem keep_refute (x y : Fields) (k : SATRefuteTM.Stack G)
    (no : ¬ ∃ f, port G R f = branch G R k) :
    back G R s word x (branch G R k) = back G R s word y (branch G R k) := by
  refine (refute_at G R s word x k).trans (Eq.trans ?_ (refute_at G R s word y k).symm)
  rcases k with (k | (k | u))
  · rcases k with (((k | (k | u)) | u) | k)
    · rfl
    · cases k <;> first | rfl | exact False.elim (no ⟨.candidate,rfl⟩)
    · rfl
    · rfl
    · rcases k with (k | u)
      · cases k <;> rfl
      · rfl
  · rfl
  · exact False.elim (no ⟨.mask,rfl⟩)

private theorem keep_back (x y : Fields) (k : SATTableMatrixTM.Stack G R)
    (no : ¬ ∃ f, port G R f = k) :
    back G R s word x k = back G R s word y k := by
  rcases k with (((a | (b | u)) | d) | e)
  · rcases a with (k | (k | u)) <;> rfl
  · exact keep_refute G R s word x y b no
  · rfl
  · cases d <;> rfl
  · rfl

theorem off_ports (x y : Fields) (k : SATTableMatrixTM.Stack G R)
    (no : ¬ ∃ f, port G R f = k) :
    (table G R s word first x).stk k = (table G R s word first y).stk k := by
  by_cases hit : ∃ j, (SATTableMatrixTM.selectPhase G R).slot j = k
  · obtain ⟨j,rfl⟩ := hit
    rw [front_at,front_at,keep_front G R s first x y j no]
  · rw [back_at G R s word first x k hit,back_at G R s word first y k hit]
    exact keep_back G R s word x y k no

end

end NPOracle.SATBlockMatrixTM
