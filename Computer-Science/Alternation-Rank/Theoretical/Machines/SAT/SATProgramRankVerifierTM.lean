import Theoretical.Machines.SAT.SATProgramRankVerifierRows
import Theoretical.Machines.SAT.SATProgramRawSignsTM
import Theoretical.Machines.SAT.SATProgramWitness

namespace NPOracle.SATProgramRankVerifierTM

open Turing StateTransition SATQueryCertificate

noncomputable section

set_option maxRecDepth 4096

def timeBound (G : Generator) (raw shape witness : Nat) : Nat :=
  2*copyClock (raw+witness)+SATProgramShapeVerifierTM.timeBound raw shape witness+
    SATProgramRawSignsTM.timeBound G raw (SATProgramAllFieldsTM.selectedClock G raw)+
    SATProgramCertifyRowsTM.chainClock G raw+2

private def out (G : Generator) (b : Bool) (s : Tapes G) : Cfg G := ⟨none,.inr (.inr (.inr (.inr b))),s⟩

private theorem bad_shape (G : Generator) (raw witness : List Bool) (c : SATProgramShapeVerifierTM.Cfg)
    (halt : c.l = none) (bad : SATProgramShapeVerifierTM.accepted c.var = false) :
    Runs G (StackPhaseLink.image (shapePhase G) (saved G raw witness) c) (out G false (afterShape G raw witness c)) 1 := by
  apply one
  unfold StackPhaseLink.image
  rw [halt]
  change some (TM2.stepAux (instructions G (control G .afterShape)) ((shapePhase G).save c.var) (afterShape G raw witness c)) = _
  simp [instructions,control,TM2.stepAux,shapePhase,Sum.elim,bad,finish,out]

private theorem option_test (b : Option Bool) : b.getD false = true ↔ b = some true := by
  cases b with
  | none => decide
  | some b => cases b <;> decide

private theorem bad_signs (G : Generator) (s : Tapes G) (c : SATProgramRawSignsTM.Cfg G)
    (halt : c.l = none) (bad : SATProgramRawSignsTM.verdict c.var ≠ some true) :
    Runs G (StackPhaseLink.image (signsPhase G) s c) (out G false (StackPhaseLink.place (signsPhase G) s c.stk)) 1 := by
  apply one
  have isFalse : (SATProgramRawSignsTM.verdict c.var).getD false = false := Bool.eq_false_iff.mpr fun yes => bad ((option_test _).mp yes)
  unfold StackPhaseLink.image
  rw [halt]
  change some (TM2.stepAux (instructions G (control G .afterSigns)) ((signsPhase G).save c.var)
    (StackPhaseLink.place (signsPhase G) s c.stk)) = _
  simp [instructions,control,TM2.stepAux,signsPhase,Sum.elim,isFalse,finish,out]

private theorem after_rows (G : Generator) (s : Tapes G) (c : SATProgramCertifyRowsTM.Cfg G)
    (halt : c.l = none) : Runs G (StackPhaseLink.image (rowsPhase G) s c)
      (out G ((SATProgramCertifyRowsTM.verdict c.var).getD false) (StackPhaseLink.place (rowsPhase G) s c.stk)) 1 := by
  apply one
  unfold StackPhaseLink.image
  rw [halt]
  change some (TM2.stepAux (instructions G (control G .afterRows)) ((rowsPhase G).save c.var)
    (StackPhaseLink.place (rowsPhase G) s c.stk)) = _
  cases h : (SATProgramCertifyRowsTM.verdict c.var).getD false <;>
    simp [instructions,control,TM2.stepAux,rowsPhase,Sum.elim,h,finish,out]

private theorem witness_length {I : ProgramRank.Instance} {witness : List Bool}
    (guard : ActualRankEncoding.checkInstance (ProgramRank.witnessShape I) witness = true) :
    I.threshold < 2^I.queries ∧ witness.length = (I.threshold+1)*I.queries := by
  by_contra bad
  unfold ActualRankEncoding.checkInstance at guard
  split at guard
  · change ThresholdEncoding.checkWitness I.threshold I.signs I.outputCircuit.eval _ witness = true at guard
    simp [ThresholdEncoding.checkWitness,bad] at guard
  · cases guard

private theorem clock_sum (a b c d : Nat) : a+b+a+c+1+d+1 = 2*a+b+c+d+2 := by omega

/-- The three real finite checks execute in one ordinary verifier. The
shape check enforces witness length, zero start, final-output alternation,
and chronological compatibility. The other phases evaluate signed
monotonicity and the actual SAT claims of every witness row. -/
theorem run_verifier_with_shape (G : Generator) {raw : List Bool} {I : ProgramRank.Instance}
    (parsed : ProgramRank.readInstance raw = some I) (witness : List Bool) :
    ∃ shape c, ActualRankEncoding.readInstance shape = some (ProgramRank.witnessShape I) ∧
      Nonempty (TM2OutputsInTime ProgramRawShapeTM.machine raw (some shape) (ProgramRawShapeTM.timeBound raw.length)) ∧
      Nonempty (EvalsToInTime (machine G).step (start G raw witness) (some c) (timeBound G raw.length shape.length witness.length)) ∧
      c.l = none ∧ verdict c.var = ProgramRank.checkInstance G I witness := by
  let A := copyClock (raw.length+witness.length)
  let S := SATProgramRawSignsTM.timeBound G raw.length (SATProgramAllFieldsTM.selectedClock G raw.length)
  let R := SATProgramCertifyRowsTM.chainClock G raw.length
  obtain ⟨shape,shapeRead,compile⟩ := ProgramRawShapeTM.compile_raw_shape parsed
  obtain ⟨sc,shapeRun,shapeStop,shapeVerdict⟩ := SATProgramShapeVerifierTM.run_compiled raw witness shape compile
  rw [ActualRankEncoding.checkEncoding,shapeRead] at shapeVerdict
  change SATProgramShapeVerifierTM.accepted sc.var = ActualRankEncoding.checkInstance (ProgramRank.witnessShape I) witness at shapeVerdict
  let B := SATProgramShapeVerifierTM.timeBound raw.length shape.length witness.length
  have shapeStage := StackPhaseLink.embed_run (shapePhase G) (shape_inj G) (fun _ => rfl) (saved G raw witness)
    SATProgramShapeVerifierTM.instructions (instructions G) (fun _ => rfl) shapeRun
  change Runs G _ _ B at shapeStage
  have head := follow G (prepare_shape G raw witness) shapeStage
  have split := ProgramRank.checkInstance_split G I witness
  cases checked : SATProgramShapeVerifierTM.accepted sc.var with
  | false =>
    have bad : ProgramRank.checkInstance G I witness = false := Bool.eq_false_iff.mpr fun yes => by
      have good := (split.mp yes).2.1
      rw [← shapeVerdict,checked] at good
      cases good
    have whole := follow G head (bad_shape G raw witness sc shapeStop checked)
    have clock : A+B+1 ≤ timeBound G raw.length shape.length witness.length := by
      change _ ≤ 2*A+B+S+R+2
      omega
    exact ⟨shape,_,shapeRead,compile,weaken G whole clock,rfl,bad.symm⟩
  | true =>
    have head := follow G head (prepare_signs G raw witness sc shapeStop checked)
    let savedWitness := withWitness G raw witness sc
    by_cases respects : Respects I.signs.graph (ProgramRank.system G I)
    · cases headed : RankHeaderTM.readHeader raw with
      | none => simp [ProgramRank.readInstance,headed] at parsed
      | some header =>
        have signRun := SATProgramRawSignsTM.run_with_archives G parsed headed respects
        have signsStage := StackPhaseLink.embed_run (signsPhase G) (signs_inj G) (fun _ => rfl) savedWitness
          (SATProgramRawSignsTM.instructions G) (instructions G) (fun _ => rfl) signRun
        change Runs G _ _ S at signsStage
        have positive : ActualRankEncoding.checkInstance (ProgramRank.witnessShape I) witness = true := shapeVerdict.symm.trans checked
        obtain ⟨threshold,length⟩ := witness_length positive
        obtain ⟨rc,rowRun,rowStop,rowVerdict⟩ := SATProgramCertifyRowsTM.run_certify_rows G parsed headed witness threshold length
        have rowsStage := bridge_rows G raw witness sc header.circuits I.queries rowRun
        change Runs G _ _ R at rowsStage
        have continued := follow G (follow G (follow G head signsStage)
          (begin_rows G raw witness sc header.circuits I.queries)) rowsStage
        let tapes := signsFinished G raw witness sc header.circuits I.queries
        let final := out G ((SATProgramCertifyRowsTM.verdict rc.var).getD false) (StackPhaseLink.place (rowsPhase G) tapes rc.stk)
        have whole := follow G continued (after_rows G tapes rc rowStop)
        have clock : A+B+A+S+1+R+1 = timeBound G raw.length shape.length witness.length := clock_sum _ _ _ _
        change Runs G _ final (A+B+A+S+1+R+1) at whole
        rw [clock] at whole
        have value : (SATProgramCertifyRowsTM.verdict rc.var).getD false = ProgramRank.checkInstance G I witness := by
          apply Bool.eq_iff_iff.mpr
          rw [option_test,rowVerdict,split]
          simp [respects,positive]
        exact ⟨shape,final,shapeRead,compile,whole,rfl,value⟩
    · obtain ⟨header,c,_,signRun,halt,correct,_⟩ := SATProgramRawSignsTM.run_raw_signs G parsed
      have rejected := bad_signs G savedWitness c halt (fun h => respects (correct.mp h))
      have signsStage := StackPhaseLink.embed_run (signsPhase G) (signs_inj G) (fun _ => rfl) savedWitness
        (SATProgramRawSignsTM.instructions G) (instructions G) (fun _ => rfl) signRun
      change Runs G _ _ S at signsStage
      have whole := follow G (follow G head signsStage) rejected
      have clock : A+B+A+S+1 ≤ timeBound G raw.length shape.length witness.length := by
        change _ ≤ 2*A+B+S+R+2
        omega
      have bad : ProgramRank.checkInstance G I witness = false := Bool.eq_false_iff.mpr fun yes => respects (split.mp yes).1
      exact ⟨shape,_,shapeRead,compile,weaken G whole clock,rfl,bad.symm⟩

theorem run_verifier (G : Generator) {raw : List Bool} {I : ProgramRank.Instance}
    (parsed : ProgramRank.readInstance raw = some I) (witness : List Bool) :
    ∃ shape c, ActualRankEncoding.readInstance shape = some (ProgramRank.witnessShape I) ∧
      Nonempty (EvalsToInTime (machine G).step (start G raw witness) (some c) (timeBound G raw.length shape.length witness.length)) ∧
      c.l = none ∧ verdict c.var = ProgramRank.checkInstance G I witness := by
  obtain ⟨shape,c,read,_,run,stop,correct⟩ := run_verifier_with_shape G parsed witness
  exact ⟨shape,c,read,run,stop,correct⟩

end

end NPOracle.SATProgramRankVerifierTM
