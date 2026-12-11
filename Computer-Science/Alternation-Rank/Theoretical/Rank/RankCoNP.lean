import Theoretical.Machines.SAT.SATGeneratedDecisionTime
import Theoretical.Hierarchy.Toda.TodaFiniteControl
import Theoretical.Hierarchy.Toda.TodaGateWriter
import Theoretical.Machines.BitOracle.BitOracleAppendInputHandoff

namespace NPOracle.NondeterministicTime.Diagonal

open Turing StateTransition TodaExistential.Timed SATQueryCertificate
open SATGeneratedDecisionTM (trace_of_iterated iterated_of_trace)

noncomputable section

variable (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (output : M.Γ M.k₁ ≃ Bool)
  (test : M.σ → Bool)

local notation "V" => (FiniteControl.restrict M input output)

def deterministic : Machine where
  base := (V).tm
  workAlphabets := FiniteControl.alphabetFinite (FiniteControl.pool M input output)
  inputAlphabet := (V).input
  Choice := Unit
  choiceFinite := inferInstance
  instructions := fun _ => (V).tm.m
  accept := test

private theorem stopped (B : FinTM2) (c : B.Cfg) (halt : c.l = none) : B.step c = none := by
  obtain ⟨l,r,t⟩ := c
  cases l with | none => rfl | some l => cases halt

/-- Restriction to the finite set of symbols that an instruction can
push also applies to a deterministic exponential-time computation. -/
theorem bounded (w : List Bool) {ticks : Nat} (d : M.Cfg)
    (run : EvalsToInTime M.step (initList M (w.map input.symm)) (some d) ticks) (stop : d.l = none) :
    (deterministic M input output test).acceptsWithin w ticks ↔ test d.var = true := by
  obtain ⟨c,⟨r⟩,rfl⟩ := FiniteControl.realize M input output w d run
  let init := initList (V).tm (w.map (V).input.symm)
  constructor
  · rintro ⟨z,n,path,_,halt,accept⟩
    have other : Run (fun _ : Unit => (V).tm.step) init n z := path
    have hz : z ∈ StateTransition.eval (V).tm.step init :=
      mem_eval.mpr ⟨reaches_of_evalsTo _ ⟨n,iterated_of_trace other⟩,stopped _ _ halt⟩
    have hc : c ∈ StateTransition.eval (V).tm.step init :=
      mem_eval.mpr ⟨reaches_of_evalsTo _ r.toEvalsTo,stopped _ _ stop⟩
    have e : z = c := Part.mem_unique hz hc
    subst z
    exact accept
  · intro yes
    exact ⟨c,r.steps,trace_of_iterated (V).tm.step r.steps r.evals_in_steps,r.steps_le_m,stop,yes⟩

private def reject (G : Generator) : SATGeneratedDecisionTM.Register G → Bool
  | .inr (.control (some false)) => true
  | _ => false

theorem generated_complement (G : Generator) :
    NEXP₂ (fun w => ¬ CircuitSATGeneratorTM.SAT (G.generate w)) := by
  let B := SATGeneratedDecisionTM.machine G
  let i : B.Γ B.k₀ ≃ Bool := Equiv.cast G.inputBool
  let o : B.Γ B.k₁ ≃ Bool := Equiv.refl Bool
  refine ⟨SATGeneratedDecisionTM.exponent G,deterministic B i o (reject G),fun w => ?_⟩
  obtain ⟨c,⟨r⟩,stop,state,_⟩ := SATGeneratedDecisionTM.run_generated_exponential G w
  have eq : w.map i.symm = SATGeneratedDecisionTM.inputBits G w :=
    BitOracleAppendInput.map_asTape G.inputBool w
  have time := r
  rw [← eq] at time
  rw [bounded B i o (reject G) w c time stop]
  change (¬ CircuitSATGeneratorTM.SAT (G.generate w)) ↔ reject G c.var = true
  rw [← decides_sat,state]
  cases decideWord (G.generate w) <;> simp [reject]

theorem conp_in_nexp {L : List Bool → Prop} (h : InNP L) : NEXP₂ (fun w => ¬L w) := by
  obtain ⟨G,e⟩ := sat_reduction h
  have eq : (fun w => ¬L w) = fun w => ¬CircuitSATGeneratorTM.SAT (G.generate w) :=
    funext fun w => propext (not_congr (e w).symm)
  rw [eq]
  exact generated_complement G

end

end NPOracle.NondeterministicTime.Diagonal
