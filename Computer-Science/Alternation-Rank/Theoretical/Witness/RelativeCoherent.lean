import Theoretical.Witness.RelativeCoherentModel
import Theoretical.Witness.QuantumOracleCircuit
import Theoretical.Machines.SAT.RawSATBatch

namespace NPOracle.OracleDiagonal.Relative.Coherent

open QuantumOracleCircuit QuantumQuery.GateCircuit

open ClockedVerifier (accepts)

variable (V : Verifier) (O : Oracle)

theorem preserve {s t k m : Nat} (space : s ≤ t) (time : k ≤ m) (c : Relative.State) :
    accepts (resume V) O t m ⟨s,k,c⟩ ↔ accepts (verifierStep V.code s) O s k c := by
  induction k generalizing c m with
  | zero =>
    cases h : verifierStep V.code s c <;> cases m <;> simp [accepts,resume,h]
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      have smaller := ih (m := m) (Nat.le_of_succ_le_succ time)
      cases h : verifierStep V.code s c with
      | halt b => simp [accepts,resume,h]
      | continueAt d => simpa only [accepts,resume,h,Nat.succ_ne_zero,ite_false,
          Nat.add_sub_cancel] using smaller d
      | choose y n =>
        simp only [accepts,resume,h,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,smaller]
      | ask w y n =>
        by_cases within : w.length ≤ s
        · have fits := within.trans space
          cases reply : O w <;> simp [accepts,resume,h,within,not_lt.mpr within,fits,reply,smaller]
        · simp [accepts,resume,h,within,not_le.mp within]

theorem verifier_gate {n : Nat} (x : Bits n) :
    (ClockedVerifier.query ((library V).step ()) ((library V).time () n)
      ((library V).space () n) ((library V).initial () (decodeAddress x))).answer O =
      (V.query (decodeAddress x)).answer O := by
  apply decide_eq_decide.mpr
  rw [Verifier.query,ClockedVerifier.query_truth,ClockedVerifier.query_truth]
  have h := RawSATBatch.nat_polynomial_eval_monotone V.clock (decodeAddress_length x)
  exact preserve V O h h _

theorem stage_gate {G : Type} {lib : Library G} {n : Nat} (s : Stage lib Unit n)
    (x : Bits s.layout.addressBits) :
    (s.question (library V) x).answer O =
      match s.kind with
      | .direct => O (decodeAddress x)
      | .verifier _ => (V.query (decodeAddress x)).answer O := by
  cases h : s.kind with
  | direct =>
    simp only [Stage.question,h]
    apply Bool.eq_iff_iff.mpr
    rw [LayerQuery.answer,@decide_eq_true_eq _ (Classical.propDecidable _)]
    rfl
  | verifier v =>
    cases v
    simp only [Stage.question,h]
    exact verifier_gate V O x

end NPOracle.OracleDiagonal.Relative.Coherent
