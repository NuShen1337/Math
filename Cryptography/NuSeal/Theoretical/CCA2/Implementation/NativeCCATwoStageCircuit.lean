import Theoretical.CCA2.Implementation.NativeCCATwoStageWiring

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! One generated NAND program for both source stages, zero initialization,
the phase/challenge boundary and the retained complete private cache. No
arbitrary host-function or efficient-simulation field occurs in the program.
-/
namespace NuSeal.NativeCCA.TwoStageCircuit
open EncodedOracleDAG ClassicalOracleBackend SamplingTwoStage SamplingModel SamplingLaw FiniteRealLaw

variable {p c ell t n s : Nat} (base : Primitive (p+1) c)
  (source0 : First base ell t n s) (source1 : Second base ell t n s)

def first : NandArithmetic.Circuit (TwoStageWiring.rawWidth base source0 source1) (TwoStageWiring.carry0 base source0) :=
  (TwoStageWiring.prepare0 base source0 source1).comp (CarryCircuit.circuit (SamplingLayout.implementation base ell t 0) source0)

def circuit : NandArithmetic.Circuit (TwoStageWiring.rawWidth base source0 source1)
    (1+FiveDomainWiring.stateWidth base ell t (count0 source0+source1.program.calls)) :=
  ((NandArithmetic.Circuit.select id).fanout (first base source0 source1)).comp
    ((TwoStageWiring.prepare1 base source0 source1).comp
      (CarryCircuit.circuit (SamplingLayout.implementation base ell t (count0 source0)) source1))

def primitive : Primitive (TwoStageWiring.keyInput base (n := n) (ell := ell) (t := t))
    (1+FiveDomainWiring.stateWidth base ell t (count0 source0+source1.program.calls)) :=
  ⟨TwoStageWiring.tape0 base source0+TwoStageWiring.tape1 base source0 source1,circuit base source0 source1⟩

theorem first_eval (pub : Bits p) (input : Bits n) (challenge : FrontendCodec.Cipher ell c t)
    (seed0 : Bits 1) (tape0 : Bits (coins0 source0)) (coin1 : Bits (TwoStageWiring.tape1 base source0 source1)) :
    (first base source0 source1).eval (TwoStageWiring.raw base source0 source1 pub input challenge (Fin.append seed0 tape0) coin1) =
      let pre := SamplingDeterministic.run (preContext base ell t pub) source0.program input (emptyRows base ell t) tape0
      Fin.append (pre.1 ∘ source0.output) (state (preContext base ell t pub) pre.2) := by
  rw [first,NandArithmetic.Circuit.eval_comp,TwoStageWiring.prepare0_eval]
  exact SamplingDeterministic.carry_run (preContext base ell t pub) source0 input (emptyRows base ell t) seed0 tape0

theorem circuit_eval (pub : Bits p) (input : Bits n) (challenge : FrontendCodec.Cipher ell c t)
    (seed0 : Bits 1) (tape0 : Bits (coins0 source0)) (seed1 : Bits 1) (tape1 : Bits (coins1 source0 source1)) :
    (circuit base source0 source1).eval
      (TwoStageWiring.raw base source0 source1 pub input challenge (Fin.append seed0 tape0) (Fin.append seed1 tape1)) =
      let pre := SamplingDeterministic.run (preContext base ell t pub) source0.program input (emptyRows base ell t) tape0
      let post := SamplingDeterministic.run (postContext base pub challenge) source1.program
        (afterInput source0 input challenge pre.1) pre.2 tape1
      Fin.append (post.1 ∘ source1.output) (state (postContext base pub challenge) post.2) := by
  rw [circuit,NandArithmetic.Circuit.eval_comp,NandArithmetic.Circuit.eval_fanout,NandArithmetic.Circuit.eval_select,first_eval,
    NandArithmetic.Circuit.eval_comp]
  simp only [Function.comp_id]
  rw [TwoStageWiring.prepare1_eval,PhaseCircuit.replace_state]
  exact SamplingDeterministic.carry_run (postContext base pub challenge) source1 _ _ seed1 tape1

theorem primitive_run (pub : Bits p) (input : Bits n) (challenge : FrontendCodec.Cipher ell c t)
    (seed0 : Bits 1) (tape0 : Bits (coins0 source0)) (seed1 : Bits 1) (tape1 : Bits (coins1 source0 source1)) :
    (primitive base source0 source1).run (TwoStageWiring.input base pub input challenge)
      (Fin.append (Fin.append seed0 tape0) (Fin.append seed1 tape1)) =
      let out := SamplingTwoStage.run pub source0 source1 input challenge (Fin.append tape0 tape1)
      Fin.append (fun _ : Fin 1 => out.1) out.2 := by
  change (circuit base source0 source1).eval
    (TwoStageWiring.raw base source0 source1 pub input challenge (Fin.append seed0 tape0) (Fin.append seed1 tape1)) = _
  rw [circuit_eval]
  simp only [SamplingTwoStage.run,SamplingDeterministic.run_native,read_state,Fin.append_left,Fin.append_right]
  have ho (post : Bits source1.wires) : post ∘ source1.output = (fun _ : Fin 1 => (post ∘ source1.output) 0) := by
    funext i
    congr 1
    exact Fin.eq_zero i
  rw [ho]

theorem gates : (circuit base source0 source1).gates =
    5+StatefulBackend.gateCount (SamplingLayout.implementation base ell t 0) source0.program+
      StatefulBackend.gateCount (SamplingLayout.implementation base ell t (count0 source0)) source1.program := by
  simp [circuit,first,TwoStageWiring.prepare0_gates,TwoStageWiring.prepare1_gates,CarryCircuit.gates_circuit]
  omega

/-- Complete law of the single enclosing NAND program, including both
extra synthesis bits and the complete final encoded private state.
-/
theorem primitive_law (pub : Bits p) (input : Bits n) (challenge : FrontendCodec.Cipher ell c t) :
    (primitive base source0 source1).law (TwoStageWiring.input base pub input challenge) =
      (SamplingTwoStage.model pub source0 source1 input challenge).map
        (fun out => Fin.append (fun _ : Fin 1 => out.1) (state (postContext base pub challenge) out.2)) := by
  apply eq_of_expect_eq
  intro test
  simp only [Primitive.law,expect_map]
  change (uniform (Bits ((1+coins0 source0)+(1+coins1 source0 source1)))).expect _ = _
  rw [expect_uniform_append]
  simp_rw [expect_uniform_append]
  simp only [primitive_run]
  have h := congrArg (fun law => law.expect (fun out => test (Fin.append (fun _ : Fin 1 => out.1) out.2)))
    (SamplingTwoStage.run_law pub source0 source1 input challenge)
  simp only [expect_map] at h
  rw [expect_uniform_append] at h
  simp only [expect_const]
  exact h

end NuSeal.NativeCCA.TwoStageCircuit
