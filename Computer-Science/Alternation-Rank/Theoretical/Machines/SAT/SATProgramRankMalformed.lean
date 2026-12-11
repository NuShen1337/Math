import Theoretical.Machines.SAT.SATProgramRankVerifierTM
import Theoretical.Machines.Core.ProgramRawShapeTotal

namespace NPOracle.SATProgramRankVerifierTM

open Turing StateTransition SATQueryCertificate

noncomputable section

set_option maxRecDepth 4096

private theorem raw_shape_rejected (raw witness : List Bool) {c : ProgramRawShapeTM.Cfg}
    (bad : c.var = .inr (.inr (some false))) (stop : c.l = none)
    (ran : Nonempty (EvalsToInTime ProgramRawShapeTM.machine.step (initList ProgramRawShapeTM.machine raw)
      (some c) (ProgramRawShapeTM.timeBound raw.length))) :
    ∃ endCfg, Nonempty (EvalsToInTime SATProgramShapeVerifierTM.machine.step (SATProgramShapeVerifierTM.start raw witness)
      (some endCfg) (ProgramRawShapeTM.timeBound raw.length+1)) ∧
      endCfg.l = none ∧ SATProgramShapeVerifierTM.accepted endCfg.var = false := by
  let p := SATProgramShapeVerifierTM.shapePhase
  let f := SATProgramShapeVerifierTM.frame witness
  have copied := StackPhaseLink.embed_run p (fun _ _ e => Sum.inl.inj e) (fun _ => rfl) f
    ProgramRawShapeTM.instructions SATProgramShapeVerifierTM.instructions (fun _ => rfl) ran
  let out : SATProgramShapeVerifierTM.Cfg := ⟨none,.inr (.inr (.inr false)),StackPhaseLink.place p f c.stk⟩
  have hand : SATProgramShapeVerifierTM.machine.step (StackPhaseLink.image p f c) = some out := by
    unfold StackPhaseLink.image
    rw [stop,bad]
    rfl
  obtain ⟨first⟩ := copied
  have continued := EvalsToInTime.trans SATProgramShapeVerifierTM.machine.step (ProgramRawShapeTM.timeBound raw.length) 1
    (SATProgramShapeVerifierTM.start raw witness) (StackPhaseLink.image p f c) (some out) first ⟨⟨1,hand⟩,le_rfl⟩
  exact ⟨out,⟨by simpa only [Nat.add_comm 1] using continued⟩,rfl,rfl⟩

private theorem shape_rejected (raw witness : List Bool) (malformed : ProgramRank.readInstance raw = none) :
    ∃ c n, Nonempty (EvalsToInTime SATProgramShapeVerifierTM.machine.step (SATProgramShapeVerifierTM.start raw witness)
      (some c) n) ∧ c.l = none ∧ SATProgramShapeVerifierTM.accepted c.var = false := by
  cases head : RankHeaderTM.readHeader raw with
  | none =>
    obtain ⟨r,run,stop,bad⟩ := ProgramRawShapeTM.reject_raw_header head
    obtain ⟨c,ran,halt,result⟩ := raw_shape_rejected raw witness bad stop run
    exact ⟨c,_,ran,halt,result⟩
  | some h =>
    cases fields : ActualRankEncoding.readFields (fun _ : Fin h.queries => ProgramRank.readProgram) h.circuits with
    | none =>
      obtain ⟨r,run,stop,bad⟩ := ProgramRawShapeTM.reject_raw_fields head fields
      obtain ⟨c,ran,halt,result⟩ := raw_shape_rejected raw witness bad stop run
      exact ⟨c,_,ran,halt,result⟩
    | some pair =>
      obtain ⟨programs,suffix⟩ := pair
      have bad : ActualRankEncoding.readCircuit h.queries suffix = none := by
        cases read : ActualRankEncoding.readCircuit h.queries suffix with
        | none => rfl
        | some pair => simp [ProgramRank.readInstance,head,fields,read] at malformed
      let shape := (ThresholdEncoding.unary h.queries++h.signs)++ProgramShapeFieldsTM.trueFields 0 h.queries++suffix
      have ran := ProgramRawShapeTM.compile_fields head fields
      have fails : ActualRankEncoding.readInstance shape = none :=
        ProgramRawShapeTM.shape_bad_output (RankHeaderTM.read_header_sign_length head) bad
      obtain ⟨c,timed,halt,result⟩ := SATProgramShapeVerifierTM.run_compiled raw witness shape ran
      exact ⟨c,_,timed,halt,by simpa [ActualRankEncoding.checkEncoding,fails] using result⟩

/-- All three malformed-input cases have a real rejecting path: invalid
headers, invalid local program lengths, and invalid output circuits. -/
theorem run_malformed (G : Generator) {raw : List Bool} (malformed : ProgramRank.readInstance raw = none) (witness : List Bool) :
    ∃ c n, Nonempty (EvalsToInTime (machine G).step (start G raw witness) (some c) n) ∧ c.l = none ∧ verdict c.var = false := by
  obtain ⟨c,n,ran,halt,bad⟩ := shape_rejected raw witness malformed
  let t := afterShape G raw witness c
  let endCfg : Cfg G := ⟨none,.inr (.inr (.inr (.inr false))),t⟩
  have enter := prepare_shape G raw witness
  have phase := StackPhaseLink.embed_run (shapePhase G) (shape_inj G) (fun _ => rfl) (saved G raw witness)
    SATProgramShapeVerifierTM.instructions (instructions G) (fun _ => rfl) ran
  have after : TM2.step (instructions G) (StackPhaseLink.image (shapePhase G) (saved G raw witness) c) = some endCfg := by
    unfold StackPhaseLink.image
    rw [halt]
    change some (TM2.stepAux (instructions G (control G .afterShape)) ((shapePhase G).save c.var) t) = _
    simp [instructions,control,TM2.stepAux,shapePhase,Sum.elim,bad,finish,endCfg]
  exact ⟨endCfg,_,follow G (follow G enter phase) (one G after),rfl,rfl⟩

theorem run_check_encoding (G : Generator) (raw witness : List Bool) :
    ∃ c n, Nonempty (EvalsToInTime (machine G).step (start G raw witness) (some c) n) ∧
      c.l = none ∧ verdict c.var = ProgramRank.checkEncoding G raw witness := by
  cases read : ProgramRank.readInstance raw with
  | none =>
    obtain ⟨c,n,ran,halt,result⟩ := run_malformed G read witness
    exact ⟨c,n,ran,halt,by simpa [ProgramRank.checkEncoding,read] using result⟩
  | some I =>
    obtain ⟨shape,c,_,ran,halt,result⟩ := run_verifier G read witness
    exact ⟨c,_,ran,halt,by simpa [ProgramRank.checkEncoding,read] using result⟩

end

end NPOracle.SATProgramRankVerifierTM
