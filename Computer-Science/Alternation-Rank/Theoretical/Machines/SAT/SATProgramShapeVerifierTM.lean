import Theoretical.Machines.SAT.SATProgramShapeVerifierTMModel
import Theoretical.Machines.Core.ProgramRawShapeTM
import Theoretical.Rank.RankWitnessPackTM
import Theoretical.Rank.RankVerifierTM

namespace NPOracle.SATProgramShapeVerifierTM

open Turing StateTransition SATQueryCertificate

noncomputable section

set_option maxRecDepth 4096

private abbrev step := TM2.step instructions
private abbrev Runs (a b : Cfg) (n : Nat) := Nonempty (EvalsToInTime step a (some b) n)

private theorem one {a b : Cfg} (h : step a = some b) : Runs a b 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩

private theorem follow {a b c : Cfg} {m n : Nat} (h : Runs a b m) (g : Runs b c n) : Runs a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step m n a b (some c) h g⟩

private theorem shape_inj : Function.Injective shapePhase.slot := fun _ _ h => Sum.inl.inj h
private theorem pack_inj : Function.Injective packPhase.slot := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl
private theorem verify_inj : Function.Injective verifyPhase.slot := fun _ _ h => Sum.inr.inj (Sum.inr.inj h)

private def between (shape witness : List Bool) : Tapes
  | .inl (.inl .output) => shape
  | .inr (.inr .witness) => witness
  | _ => []

private theorem shape_done (shape witness : List Bool) :
    StackPhaseLink.image shapePhase (frame witness) (haltList ProgramRawShapeTM.machine shape) =
      ⟨some (.inr (.inr (.inr .pack))),.inl (.inl {}),between shape witness⟩ := by
  have eq := StackPhaseLink.place_agrees shapePhase shape_inj (frame witness) (between shape witness)
    (haltList ProgramRawShapeTM.machine shape).stk (fun k => by rcases k with (k|k) <;> cases k <;> rfl)
    (fun k outside => by
      rcases k with (k|(k|k))
      · exact False.elim (outside ⟨k,rfl⟩)
      · rfl
      · cases k <;> rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem pack_start (shape witness : List Bool) :
    StackPhaseLink.image packPhase (frame witness) (RankWitnessPackTM.start shape witness) =
      ⟨some (.inr (.inl .scan)),.inr (.inl none),between shape witness⟩ := by
  have eq := StackPhaseLink.place_agrees packPhase pack_inj (frame witness) (between shape witness)
    (RankWitnessPackTM.start shape witness).stk (fun k => by cases k <;> rfl) (fun k outside => by
      rcases k with ((k|k)|(k|k))
      · cases k with
        | output => exact False.elim (outside ⟨.instanceBits,rfl⟩)
        | _ => rfl
      · rfl
      · rfl
      · cases k <;> rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem pack_done (witness packed : List Bool) :
    StackPhaseLink.image packPhase (frame witness) (haltList RankWitnessPackTM.machine packed) =
      ⟨some (.inr (.inr (.inr .verify))),.inr (.inl none),between [] packed⟩ := by
  have eq := StackPhaseLink.place_agrees packPhase pack_inj (frame witness) (between [] packed)
    (haltList RankWitnessPackTM.machine packed).stk (fun k => by cases k <;> rfl) (fun k outside => by
      rcases k with ((k|k)|(k|k))
      · cases k <;> rfl
      · rfl
      · rfl
      · cases k with
        | witness => exact False.elim (outside ⟨.output,rfl⟩)
        | _ => rfl)
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem verify_start (packed : List Bool) :
    StackPhaseLink.image verifyPhase (frame []) (initList RankVerifierTM.machine packed) =
      ⟨some (.inr (.inr (.inl .readSize))),.inr (.inr (.inl (.bit none))),between [] packed⟩ := by
  rw [← RankVerifierTM.initialConfig_eq]
  have eq := StackPhaseLink.place_agrees verifyPhase verify_inj (frame []) (between [] packed)
    (RankVerifierTM.initialConfig packed).stk (fun k => by cases k <;> rfl) (fun k outside => by
      rcases k with ((k|k)|(k|k))
      · cases k <;> rfl
      · rfl
      · rfl
      · exact False.elim (outside ⟨k,rfl⟩))
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem halt_label (c : RankVerifierTM.Cfg) (stop : RankVerifierTM.machine.step c = none) : c.l = none := by
  obtain ⟨l,r,t⟩ := c
  cases l with
  | none => rfl
  | some l => cases stop

private theorem terminal (c : RankVerifierTM.Cfg) (stop : c.l = none) :
    step (StackPhaseLink.image verifyPhase (frame []) c) =
      some ⟨none,.inr (.inr (.inr (RankVerifierTM.accepted c))),StackPhaseLink.place verifyPhase (frame []) c.stk⟩ := by
  obtain ⟨l,r,t⟩ := c
  change l = none at stop
  subst l
  cases r <;> first | rfl | rename_i b; cases b <;> rfl

/-- Run the ordinary rank witness verifier on the physically compiled
shape of the SAT instance. The original witness is already on its own
input tape and is framed with the new instance on the machine. -/
theorem run_compiled (raw witness shape : List Bool)
    (compile : Nonempty (TM2OutputsInTime ProgramRawShapeTM.machine raw (some shape) (ProgramRawShapeTM.timeBound raw.length))) :
    ∃ c : Cfg, Nonempty (EvalsToInTime machine.step (start raw witness) (some c) (timeBound raw.length shape.length witness.length)) ∧
      c.l = none ∧ accepted c.var = ActualRankEncoding.checkEncoding shape witness := by
  have produced := StackPhaseLink.embed_run shapePhase shape_inj (fun _ => rfl) (frame witness)
    ProgramRawShapeTM.instructions instructions (fun _ => rfl) compile
  have launchPack : step (StackPhaseLink.image shapePhase (frame witness) (haltList ProgramRawShapeTM.machine shape)) =
      some (StackPhaseLink.image packPhase (frame witness) (RankWitnessPackTM.start shape witness)) := by
    rw [shape_done,pack_start]
    rfl
  let packed := RankVerifierTM.pack shape witness
  have packaged := StackPhaseLink.embed_run packPhase pack_inj (fun _ => rfl) (frame witness)
    RankWitnessPackTM.instructions instructions (fun _ => rfl) (RankWitnessPackTM.run_pack shape witness)
  have launchVerify : step (StackPhaseLink.image packPhase (frame witness) (haltList RankWitnessPackTM.machine packed)) =
      some (StackPhaseLink.image verifyPhase (frame []) (initList RankVerifierTM.machine packed)) := by
    rw [pack_done,verify_start]
    rfl
  obtain ⟨c,actual,halt,correct⟩ := RankVerifierTM.run_verifier shape witness
  have verified := StackPhaseLink.embed_run verifyPhase verify_inj (fun _ => rfl) (frame []) RankVerifierTM.instructions
    instructions (fun _ => rfl) actual
  have whole := follow (follow (follow (follow (follow produced (one launchPack)) packaged) (one launchVerify)) verified)
    (one (terminal c (halt_label c halt)))
  have count (a b c : Nat) : a+1+b+1+c+1 = a+b+c+3 := by omega
  rw [count] at whole
  exact ⟨_,whole,rfl,correct⟩

theorem run_witness_shape {raw : List Bool} {I : ProgramRank.Instance} (parsed : ProgramRank.readInstance raw = some I)
    (witness : List Bool) :
    ∃ shape c, ActualRankEncoding.readInstance shape = some (ProgramRank.witnessShape I) ∧
      Nonempty (EvalsToInTime machine.step (start raw witness) (some c) (timeBound raw.length shape.length witness.length)) ∧
      c.l = none ∧ accepted c.var = ActualRankEncoding.checkInstance (ProgramRank.witnessShape I) witness := by
  obtain ⟨shape,read,run⟩ := ProgramRawShapeTM.compile_raw_shape parsed
  obtain ⟨c,timed,halt,correct⟩ := run_compiled raw witness shape run
  exact ⟨shape,c,read,timed,halt,by simpa [ActualRankEncoding.checkEncoding,read] using correct⟩

end

end NPOracle.SATProgramShapeVerifierTM
