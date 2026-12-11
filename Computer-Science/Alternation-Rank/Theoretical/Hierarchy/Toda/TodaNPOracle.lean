import Theoretical.Machines.Core.GeneratedBitQuery
import Theoretical.Hierarchy.Toda.TodaWordWriter
import Theoretical.Hierarchy.Advice.AdaptiveSATContainment

namespace NPOracle.TodaExistential.Timed

open BitOracleTime BitOracleReplay BitQuerySubstitution Polynomial

variable {L K : List Bool → Prop}

theorem sat_answers (h : InNP L) :
    ∃ (B : Machine) (q : Polynomial Nat), Answers B RawSATBatch.answerBit L q := by
  obtain ⟨G,hG⟩ := sat_reduction h
  refine ⟨GeneratedBitQuery.machine G, GeneratedBitQuery.time G, fun raw => ?_⟩
  have eq : characteristic L raw = RawSATBatch.answerBit (G.generate raw) := by
    apply Bool.eq_iff_iff.mpr
    simp only [characteristic, RawSATBatch.answerBit, decide_eq_true_eq, hG]
  rw [eq]
  exact GeneratedBitQuery.run G _ raw

theorem replace_deterministic (h : InNP L) {M : Machine} {p : Polynomial Nat}
    {f : List Bool → List Bool} (run : ComputesIn M L p f) :
    ∃ (A : Machine) (t : Polynomial Nat), ComputesIn A CircuitSATGeneratorTM.SAT t f := by
  obtain ⟨B,q,ans⟩ := sat_answers h
  refine ⟨substitute M B, clock M X p q, fun w => ?_⟩
  exact BitQuerySubstitution.replay (M := M) (inputSize := X) (p := p) (n := w.length)
    (raw := w) (out := f w) ans (by simp) (run w)

/-- The tape and the output function are unchanged. This does not require a
time bound on hypothetical answer histories outside the original run. -/
theorem replace_random_tapes (h : InNP L) (M : Machine) (coins p : Polynomial Nat) :
    ∃ (A : Machine) (t : Polynomial Nat), ∀ (w : List Bool) (u : Transcript (coins.eval w.length))
      (out : List Bool), Returns M (characteristic L) (RawSATBatch.beforeInput w u) out (p.eval w.length) →
      Returns A RawSATBatch.answerBit (RawSATBatch.beforeInput w u) out (t.eval w.length) := by
  obtain ⟨B,q,ans⟩ := sat_answers h
  let size : Polynomial Nat := X + 1 + X + coins
  refine ⟨substitute M B, clock M size p q, fun w u out run => ?_⟩
  apply BitQuerySubstitution.replay ans _ run
  simp only [RawSATBatch.beforeInput, SATQueryCertificate.frame, List.length_append,
    ThresholdEncoding.unary_length, List.length_ofFn, size, eval_add, eval_X, eval_one]

theorem replace_randomized (h : InNP L) (alg : RandomizedWith L K) : BPPWithSAT K := by
  obtain ⟨M,c,p,works⟩ := alg
  obtain ⟨A,t,sub⟩ := replace_random_tapes h M c p
  refine ⟨A,c,t,fun w => ?_⟩
  obtain ⟨out,run,err⟩ := works w
  exact ⟨out,fun u => sub w u [out u] (run u),err⟩

theorem np_three_blocks (h : InNP L) (alg : RandomizedWith L K) :
    ThreeBlockTime.Defines true (characteristic K) ∧ ThreeBlockTime.Defines false (characteristic K) :=
  adaptive_containment K (replace_randomized h alg)

end NPOracle.TodaExistential.Timed
