import Theoretical.CCA2.Games.NativeCCASeedMembership

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! One actual NAND query-history controller. It runs the complete two-stage
simulator then tests its trusted public occurrence list for a supplied target.
The target becomes the reduction's own private seed in the final CPA wrapper.
This component is not yet the ciphertext-only fixed-coordinate wrapper.
-/
namespace NuSeal.NativeCCA.QueryController
open EncodedOracleDAG ClassicalOracleBackend SamplingTwoStage SamplingModel SamplingLaw SamplingAgreement FiniteRealLaw

variable {p c ell t n s : Nat} (base : Primitive (p+1) c)
  (source0 : First base ell t n s) (source1 : Second base ell t n s)

abbrev q := count0 source0+source1.program.calls
abbrev stateWidth := FiveDomainWiring.stateWidth base ell t (q base source0 source1)
abbrev dataWidth := ell+TwoStageWiring.keyInput base (n := n) (ell := ell) (t := t)
abbrev coinWidth := TwoStageWiring.tape0 base source0+TwoStageWiring.tape1 base source0 source1
abbrev rawWidth := dataWidth base (n := n) (ell := ell) (t := t)+coinWidth base source0 source1
abbrev workWidth := rawWidth base source0 source1+(1+stateWidth base source0 source1)

def input (target : Bits ell) (pub : Bits p) (x : Bits n) (challenge : FrontendCodec.Cipher ell c t) :
    Bits (dataWidth base (n := n) (ell := ell) (t := t)) := Fin.append target (TwoStageWiring.input base pub x challenge)

def runLabels : Fin (TwoStageWiring.rawWidth base source0 source1) → Fin (rawWidth base source0 source1) :=
  Fin.addCases (fun i => (i.natAdd ell).castAdd (coinWidth base source0 source1))
    (fun i => i.natAdd (dataWidth base (n := n) (ell := ell) (t := t)))

def memberLabels : Fin ((ell+stateWidth base source0 source1)+1) → Fin (workWidth base source0 source1) :=
  Fin.addCases
    (Fin.addCases (fun i => (i.castAdd (TwoStageWiring.keyInput base (n := n) (ell := ell) (t := t))).castAdd
      (coinWidth base source0 source1) |>.castAdd (1+stateWidth base source0 source1))
      (fun i => (i.natAdd 1).natAdd (rawWidth base source0 source1)))
    (fun _ : Fin 1 => (((((0 : Fin 1).castAdd (coins0 source0)).castAdd (TwoStageWiring.tape1 base source0 source1)).natAdd
      (dataWidth base (n := n) (ell := ell) (t := t))).castAdd (1+stateWidth base source0 source1)))

def circuit : NandArithmetic.Circuit (rawWidth base source0 source1) 1 :=
  ((NandArithmetic.Circuit.select id).fanout ((TwoStageCircuit.circuit base source0 source1).relabel (runLabels base source0 source1))).comp
    ((SeedMembership.primitive base ell t (q base source0 source1)).circuit.relabel (memberLabels base source0 source1))

def primitive : Primitive (dataWidth base (n := n) (ell := ell) (t := t)) 1 :=
  ⟨coinWidth base source0 source1,circuit base source0 source1⟩

theorem runLabels_eval (target : Bits ell) (pub : Bits p) (x : Bits n) (challenge : FrontendCodec.Cipher ell c t)
    (coin0 : Bits (TwoStageWiring.tape0 base source0)) (coin1 : Bits (TwoStageWiring.tape1 base source0 source1)) :
    Fin.append (input base target pub x challenge) (Fin.append coin0 coin1) ∘ runLabels base source0 source1 =
      TwoStageWiring.raw base source0 source1 pub x challenge coin0 coin1 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [runLabels,input,TwoStageWiring.raw]

theorem memberLabels_eval (target : Bits ell) (pub : Bits p) (x : Bits n) (challenge : FrontendCodec.Cipher ell c t)
    (coin0 : Bits (TwoStageWiring.tape0 base source0)) (coin1 : Bits (TwoStageWiring.tape1 base source0 source1))
    (guess : Bits 1) (old : Bits (stateWidth base source0 source1)) :
    Fin.append (Fin.append (input base target pub x challenge) (Fin.append coin0 coin1)) (Fin.append guess old) ∘ memberLabels base source0 source1 =
      Fin.append (Fin.append target old) (fun _ : Fin 1 => coin0 ((0 : Fin 1).castAdd (coins0 source0))) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [memberLabels,input]
  · simp [memberLabels]

theorem primitive_run (target : Bits ell) (pub : Bits p) (x : Bits n) (challenge : FrontendCodec.Cipher ell c t)
    (seed0 : Bits 1) (tape0 : Bits (coins0 source0)) (seed1 : Bits 1) (tape1 : Bits (coins1 source0 source1)) :
    (primitive base source0 source1).run (input base target pub x challenge)
      (Fin.append (Fin.append seed0 tape0) (Fin.append seed1 tape1)) =
      let out := SamplingTwoStage.run pub source0 source1 x challenge (Fin.append tape0 tape1)
      fun _ : Fin 1 => decide (target ∈ seeds (readRows base out.2)) := by
  change (circuit base source0 source1).eval
    (Fin.append (input base target pub x challenge) (Fin.append (Fin.append seed0 tape0) (Fin.append seed1 tape1))) = _
  have hr : ((TwoStageCircuit.circuit base source0 source1).relabel (runLabels base source0 source1)).eval
      (Fin.append (input base target pub x challenge) (Fin.append (Fin.append seed0 tape0) (Fin.append seed1 tape1))) =
      (TwoStageCircuit.circuit base source0 source1).eval
        (TwoStageWiring.raw base source0 source1 pub x challenge (Fin.append seed0 tape0) (Fin.append seed1 tape1)) := by
    rw [NandArithmetic.Circuit.eval_relabel,runLabels_eval]
  rw [circuit,NandArithmetic.Circuit.eval_comp,NandArithmetic.Circuit.eval_fanout,NandArithmetic.Circuit.eval_select]
  rw [hr,TwoStageCircuit.circuit_eval]
  simp only [Function.comp_id]
  dsimp only [SeedMembership.primitive]
  rw [NandArithmetic.Circuit.eval_relabel,memberLabels_eval]
  change (SeedMembership.primitive base ell t _).run (Fin.append target (state (postContext base pub challenge) _)) _ = _
  rw [SeedMembership.primitive_run]
  simp only [SamplingTwoStage.run,SamplingDeterministic.run_native,read_state,Fin.append_left,Fin.append_right]

theorem gates : (circuit base source0 source1).gates =
    10+StatefulBackend.gateCount (SamplingLayout.implementation base ell t 0) source0.program+
      StatefulBackend.gateCount (SamplingLayout.implementation base ell t (count0 source0)) source1.program+
        (q base source0 source1)*(7*ell+10) := by
  simp [circuit,TwoStageCircuit.gates,SeedMembership.gates]
  ring

theorem primitive_law (target : Bits ell) (pub : Bits p) (x : Bits n) (challenge : FrontendCodec.Cipher ell c t) :
    (primitive base source0 source1).law (input base target pub x challenge) =
      (uniform (Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t))).map (fun full =>
        fun _ : Fin 1 => decide (target ∈
          (Frontend.fixedTable (FrontendCodec.wordEncrypt base pub) (InteractionLazy.oracles full) challenge source0 source1 x).2)) := by
  apply eq_of_expect_eq
  intro test
  simp only [Primitive.law,expect_map]
  change (uniform (Bits ((1+coins0 source0)+(1+coins1 source0 source1)))).expect _ = _
  rw [expect_uniform_append]
  simp_rw [expect_uniform_append]
  simp only [primitive_run,expect_const]
  have h := congrArg (fun law => law.expect test)
    (SamplingTwoStage.complete_native_two_stage_observation_law pub source0 source1 x challenge
      (fun _ history => (fun _ : Fin 1 => decide (target ∈ history))))
  simp only [expect_map] at h
  rw [expect_uniform_append] at h
  exact h

end NuSeal.NativeCCA.QueryController
