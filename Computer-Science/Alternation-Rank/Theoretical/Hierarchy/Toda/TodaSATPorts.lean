import Theoretical.Hierarchy.Toda.TodaSATPortsModel
import Theoretical.Machines.SAT.PaddedSATWitnessTM
import Theoretical.Hierarchy.Toda.TodaCollapse

namespace NPOracle.TodaExistential.Timed

open Turing StateTransition Polynomial RawSATBatch

namespace SATPorts

open PaddedSATWitnessTM

private theorem begin_run (w a : List Bool) :
    StackPhaseLink.image phase (fun _ => []) (start w a) =
      ⟨some wrapper.main,wrapper.initialState,bank w a [] []⟩ := by
  refine congrArg (TM2.Cfg.mk (some wrapper.main) wrapper.initialState) ?_
  apply StackPhaseLink.place_agrees _ (fun _ _ h => Sum.inr.inj h)
  · intro k; rfl
  · rintro (i | k) h
    · fin_cases i <;> rfl
    · exact False.elim (h ⟨k,rfl⟩)

private theorem clock_eq (n : Nat) : clock.eval n = timeBound n + 1 := by
  simp only [clock,timeBound,SATWitnessVerificationTM.timeBound,SATQueryCertificate.checkClock,
    eval_add,eval_mul,eval_pow,eval_ofNat,eval_X,eval_one]

theorem evaluate (w : List Bool) (x : Transcript w.length) :
    SATPorts.verifier.runs clock w (List.ofFn x) [] [] ((paddedCircuit w.length w).eval x) := by
  obtain ⟨d,h,halt,ans⟩ := run_padded w le_rfl x
  obtain ⟨steps⟩ := StackPhaseLink.embed_run phase (fun _ _ h => Sum.inr.inj h) (fun _ => rfl)
    (fun _ => []) instructions program (fun _ => rfl) h
  rw [begin_run] at steps
  let im := StackPhaseLink.image phase (fun _ => []) d
  let last := TM2.stepAux (program none) im.var im.stk
  have e : wrapper.step im = some last := by
    unfold last im StackPhaseLink.image
    rw [halt]
    rfl
  have finish : EvalsToInTime wrapper.step im (some last) 1 := ⟨⟨1,e⟩,le_rfl⟩
  refine ⟨last,?_,rfl,?_⟩
  · rw [clock_eq,Nat.add_comm]
    exact ⟨EvalsToInTime.trans wrapper.step _ _ _ _ _ steps finish⟩
  · have read : im.stk (.inr results) = d.stk results :=
      StackPhaseLink.place_here phase (fun _ _ e => Sum.inr.inj e) (fun _ => []) d.stk results
    have empty : im.stk (.inl 0) = [] :=
      StackPhaseLink.place_other phase (fun _ => []) d.stk (.inl 0) (by rintro ⟨k,h⟩; cases h)
    change Function.update im.stk (.inl 0)
      (((im.stk (.inr results)).head?.getD false) :: im.stk (.inl 0)) (.inl 0) =
        [((paddedCircuit w.length w).eval x)]
    rw [Function.update_self,read,empty,← ans]
    cases d.stk results <;> rfl

end SATPorts

private theorem sat_witness_machine :
    ∃ P : WitnessProblem, P.Total ∧ ∀ w, P.language w ↔ CircuitSATGeneratorTM.SAT w := by
  obtain ⟨W,time,run⟩ := Ports.compile SATPorts.verifier true X 0 0 SATPorts.clock
  let P : WitnessProblem := ⟨W,time,X⟩
  have checks (w : List Bool) (x : Transcript (P.witness.eval w.length)) :
      W.Runs (time.eval w.length) (fixedInput w) x
        ((paddedCircuit w.length w).eval (fun i => x (i.cast (eval_X (x := w.length) (R := Nat)).symm))) := by
    let y : Transcript w.length := fun i => x (i.cast (eval_X (x := w.length) (R := Nat)).symm)
    have same : List.ofFn x = List.ofFn y := by
      have transport {l m : Nat} (e : m = l) (v : Transcript l) :
          List.ofFn v = List.ofFn (fun i => v (i.cast e)) := by subst m; rfl
      exact transport (eval_X (x := w.length) (R := Nat)).symm x
    have h := run w _ _ _ _ x (by simp) (by simp) (by simp) (by simpa using same) (SATPorts.evaluate w y)
    simpa using h
  refine ⟨P,fun w x => ⟨_,checks w x⟩,fun w => ?_⟩
  have equiv : CircuitSATGeneratorTM.SAT w ↔ ∃ x, (paddedCircuit w.length w).eval x = true := by
    rw [← BatchAdvice.circuit_sat_bit_true,padded_circuit_sat_bit _ _ le_rfl]
    exact (@decide_eq_true_iff _ (Classical.propDecidable _)).symm
  rw [equiv]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(W.circuit_eval _ _ _ _ (checks w x)).symm.trans
      (W.circuit_eval (fixedInput w) x (time.eval w.length) true hx)⟩
  · rintro ⟨y,hy⟩
    let x : Transcript (P.witness.eval w.length) := fun i => y (i.cast eval_X)
    refine ⟨x,?_⟩
    have e : (fun i => x (i.cast (eval_X (x := w.length) (R := Nat)).symm)) = y := by
      funext i
      exact congrArg y (Fin.ext rfl)
    have h := checks w x
    rw [e,hy] at h
    exact h

theorem sat_in_np : InNP CircuitSATGeneratorTM.SAT := by
  obtain ⟨P,total,h⟩ := sat_witness_machine
  exact ⟨P,total,funext fun w => propext (h w)⟩

end NPOracle.TodaExistential.Timed
