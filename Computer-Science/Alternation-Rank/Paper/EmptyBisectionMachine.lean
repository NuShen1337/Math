import Paper.EmptyBisectionTrace
import Theoretical.Machines.BitOracle.BitOraclePrecomposeTrace
import Theoretical.Machines.BitOracle.BitBatchSubstitution
import Theoretical.Machines.Core.GeneratedBitQuery
import Theoretical.Machines.SAT.RawSATBatchTimedReply

namespace NPOracle.EmptyRaw

open Turing BitOracleTime BitQuerySubstitution RawSATBatch Polynomial BitEmit
open NegativeRaw ThresholdEncoding SATQueryCertificate

theorem prepare_clock : Writes id prepare := by
  have h : Writes id header := (Writes.input id).pair (Writes.fixed _ [])
  exact rounds_clock.unary.append (h.map BitEmit.reverse)

private theorem source :
    ∃ (M : Machine) (p : Polynomial Nat), ∀ w : List Bool, ∃ out qs,
      TracedReturns M answer w out (p.eval w.length) qs ∧
      qs.length = rounds w ∧ out.length = rounds w ∧
      IsRank (EmptyIndependent.empty (D0.width w)) (D0.eval w) (topSystem _) (readNat out) := by
  obtain ⟨G,hG⟩ := prepare_clock.computes
  obtain ⟨p,hp⟩ := core_clock
  obtain ⟨r,hr⟩ := rounds_clock.bound
  obtain ⟨s,hs⟩ := prepare_clock.length.bound
  let A := timedGenerator G
  let M := BitOraclePrecompose.machine A.tm A.inputAlphabet A.outputAlphabet loaded
  refine ⟨M,G.clock + (r + 1 + p) + 2*s + 4, fun w => ?_⟩
  obtain ⟨c,qs,tr,halt,count,len,rank⟩ := prepared w
  have front : TM2OutputsInTime A.tm (w.map A.inputAlphabet.symm)
      (some ((prepare w).map A.outputAlphabet.symm)) (G.clock.eval w.length) := by
    rw [← hG]
    exact A.outputsFun w
  have full := BitOraclePrecompose.precompose_trace (A := A.tm) (B := loaded) (oracle := answer)
    (input := A.inputAlphabet) (output := A.outputAlphabet) _ (prepare w) c halt _ _ qs front tr
  refine ⟨c.stk .output,qs,⟨BitOraclePrecompose.finished A.tm loaded c,?_,rfl,?_⟩,count,len,rank⟩
  · refine full.widen ?_
    have rh : rounds w ≤ r.eval w.length := hr w
    have sh : (prepare w).length ≤ s.eval w.length := hs w
    have ph := hp w
    simp only [eval_add,eval_one,eval_mul,eval_ofNat]
    omega
  · exact (congrArg (fun t => t.map loaded.outputAlphabet)
      (BitOraclePrecompose.second_stack (A := A.tm) (B := loaded) c loaded.base.k₁)).trans
        (List.map_id (c.stk .output))

/-- One fixed machine for all circuit words. The trace counts actual unary
oracle requests, including the calls made by the compiled translator. -/
theorem exact_machine :
    ∃ (M : Machine) (p : Polynomial Nat), ∀ w : List Bool, ∃ out qs,
      TracedReturns M (characteristic language) w out (p.eval w.length) qs ∧
      qs.length = rounds w ∧ out.length = rounds w ∧
      IsRank (EmptyIndependent.empty (D0.width w)) (D0.eval w) (topSystem _) (readNat out) := by
  obtain ⟨M,p,src⟩ := source
  obtain ⟨G,hG⟩ := translate_clock.computes
  let B := GeneratedBitQuery.machine G
  let q := GeneratedBitQuery.time G
  have sub : TracedAnswers B (characteristic language) translate q := by
    rw [← hG]
    exact GeneratedBitQuery.traced G _
  refine ⟨substitute M B,BitQuerySubstitution.clock M X p q,fun w => ?_⟩
  obtain ⟨out,qs,run,count,len,rank⟩ := src w
  refine ⟨out,qs.map translate,?_,by rw [List.length_map,count],len,rank⟩
  exact replay_trace (M := M) (inputSize := X) (p := p) (n := w.length) sub
    (eval_X.symm) run

end NPOracle.EmptyRaw
