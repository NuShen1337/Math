import Theoretical.Machines.SAT.SATProgramCertifyRowsTM

namespace NPOracle.SATProgramCertifyRowsTM

open Turing StateTransition SATQueryCertificate Polynomial

noncomputable section

private def rowFactor (G : Generator) : Nat :=
  22+(SATProgramHistoryCallTM.clearSlots G).length*(7*StackRunSize.machineBound (SATProgramFieldDecisionTM.machine G)+1)

def certificateExponent (G : Generator) : Polynomial Nat :=
  (SATGeneratedDecisionTM.exponent G).comp (C 3*X+C 1) + C 3*X + C (rowFactor G+8)

private theorem coordinate_bound (G : Generator) (L : Nat) :
    SATProgramCertifyTranscriptTM.coordinateClock G L (ProgramRank.localFieldTime G L) ≤
      rowFactor G*(2^L*2^(SATGeneratedDecisionTM.exponent G).eval (3*L+1)) := by
  let x := 2^(SATGeneratedDecisionTM.exponent G).eval (3*L+1)
  let B := 2^L*x
  let m := StackRunSize.machineBound (SATProgramFieldDecisionTM.machine G)
  let s := (SATProgramHistoryCallTM.clearSlots G).length
  let t := ProgramRank.localFieldTime G L
  have size : L+1 ≤ B := (Nat.lt_two_pow_self (n := L)).trans_le (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have query : x ≤ B := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have run : t ≤ 7*B := by change 5*L+6+x ≤ 7*B; omega
  have growth : L+t*m+1 ≤ (7*m+1)*B := by
    have a : L+t*m+1 = L+1+t*m := by omega
    have b : (7*m+1)*B = B+7*B*m := by ring
    rw [a,b]
    exact Nat.add_le_add size (Nat.mul_le_mul_right m run)
  have mem := Nat.mul_le_mul_left s growth
  have fixed : 6*(L+1)+t+5+2*L+4 ≤ 22*B := by omega
  have all := Nat.add_le_add fixed mem
  have clk : 22*B+s*((7*m+1)*B) = (22+s*(7*m+1))*B := by ring
  rw [clk] at all
  have a : 6*(L+1)+t+5+2*L+4+s*(L+t*m+1) = 6*(L+1)+t+s*(L+t*m+1)+5+2*L+4 := by omega
  rw [a] at all
  exact all

theorem chainClock_exponential (G : Generator) (n : Nat) : chainClock G n ≤ 2^(certificateExponent G).eval n := by
  let e := (SATGeneratedDecisionTM.exponent G).eval (3*n+1)
  let B := 2^n*2^e
  let D := 2^n*B
  let E := 2^n*D
  let K := rowFactor G
  have nB : n+1 ≤ B := (Nat.lt_two_pow_self (n := n)).trans_le (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have BD : B ≤ D := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have DE : D ≤ E := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have c := coordinate_bound G n
  change _ ≤ K*B at c
  have C : n*SATProgramCertifyTranscriptTM.coordinateClock G n (ProgramRank.localFieldTime G n) ≤ K*D := by
    have h := Nat.mul_le_mul (Nat.lt_two_pow_self (n := n)).le c
    have eq : 2^n*(K*B) = K*D := by unfold D; ring
    rwa [eq] at h
  have row : roundClock G n ≤ (K+7)*D := by
    have rest : 1+4*n+6 ≤ 7*D := by omega
    have h := Nat.add_le_add C rest
    rw [← Nat.add_mul] at h
    unfold roundClock SATProgramCertifyTranscriptTM.transcriptClock
    have eq (a b : Nat) : a+1+b+6 = a+(1+b+6) := by omega
    rwa [eq]
  have total : chainClock G n ≤ (K+8)*E := by
    have h := Nat.mul_le_mul_left (2^n) row
    have eq : 2^n*((K+7)*D) = (K+7)*E := by unfold E; ring
    rw [eq] at h
    unfold chainClock
    have out : (K+8)*E = (K+7)*E+E := by ring
    rw [out]
    omega
  have cap : K+8 ≤ 2^(K+8) := Nat.lt_two_pow_self.le
  have power : 2^(K+8)*E = 2^(e+3*n+(K+8)) := by
    have eq : e+3*n+(K+8) = (K+8)+(n+(n+(n+e))) := by omega
    rw [eq]
    simp only [Nat.pow_add,E,D,B]
  have exponent : (certificateExponent G).eval n = e+3*n+(K+8) := by
    simp [certificateExponent,Polynomial.eval_comp,e,K]
  rw [exponent,← power]
  exact total.trans (Nat.mul_le_mul_right E cap)

/-- Mathematical witnesses that pass the physical format guard are
certified using one polynomial exponent in the original input length. -/
theorem run_certify_rows_exponential (G : Generator) {raw : List Bool} {I : ProgramRank.Instance} {header : RankHeaderTM.Header}
    (parsed : ProgramRank.readInstance raw = some I) (headed : RankHeaderTM.readHeader raw = some header)
    (witness : List Bool) (threshold : I.threshold < 2^I.queries) (length : witness.length = (I.threshold+1)*I.queries) :
    ∃ c : Cfg G, Nonempty (EvalsToInTime (machine G).step (start G header.circuits witness I.queries) (some c)
      (2^(certificateExponent G).eval raw.length)) ∧ c.l = none ∧ (verdict c.var = some true ↔ ProgramRank.certifyRows G I witness) := by
  obtain ⟨c,timed,stopped,correct⟩ := run_certify_rows G parsed headed witness threshold length
  exact ⟨c,weaken G timed (chainClock_exponential G raw.length),stopped,correct⟩

end

end NPOracle.SATProgramCertifyRowsTM
