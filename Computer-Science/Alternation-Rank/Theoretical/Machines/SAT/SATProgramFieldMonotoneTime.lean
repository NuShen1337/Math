import Theoretical.Machines.SAT.SATProgramFieldMonotoneTM

namespace NPOracle.SATProgramFieldMonotoneTM

open Turing StateTransition SATQueryCertificate Polynomial

noncomputable section

def fieldClockConstant (G : Generator) : Nat :=
  2*(18+(SATProgramHistoryCallTM.clearSlots G).length *
    (7*StackRunSize.machineBound (SATProgramFieldDecisionTM.machine G)+1))+14

def fieldExponent (G : Generator) : Polynomial Nat :=
  (SATGeneratedDecisionTM.exponent G).comp (C 3 * X + C 1) + C 3 * X + C (fieldClockConstant G)

private theorem local_bound (G : Generator) (n : Nat) :
    ProgramRank.localFieldTime G n ≤ 7*(2^n*2^(SATGeneratedDecisionTM.exponent G).eval (3*n+1)) := by
  let t := 2^(SATGeneratedDecisionTM.exponent G).eval (3*n+1)
  have nt : n+1 ≤ 2^n*t := (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have st : t ≤ 2^n*t := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  change 5*n+6+t ≤ 7*(2^n*t)
  omega

private theorem round_bound (G : Generator) (n : Nat) :
    roundTime G n ≤ fieldClockConstant G * (2^n*2^(SATGeneratedDecisionTM.exponent G).eval (3*n+1)) := by
  let B := 2^n*2^(SATGeneratedDecisionTM.exponent G).eval (3*n+1)
  let s := (SATProgramHistoryCallTM.clearSlots G).length
  let m := StackRunSize.machineBound (SATProgramFieldDecisionTM.machine G)
  let t := ProgramRank.localFieldTime G n
  let call := SATProgramHistoryCallTM.callTime G n t
  have size : n+1 ≤ B := (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have time : t ≤ 7*B := local_bound G n
  have grow : n+t*m+1 ≤ (7*m+1)*B := by
    have h := Nat.add_le_add size (Nat.mul_le_mul_right m time)
    have a : n+t*m+1 = n+1+t*m := by omega
    have b : (7*m+1)*B = B+7*B*m := by ring
    rw [a,b]
    exact h
  have calls : call ≤ (18+s*(7*m+1))*B := by
    have h := Nat.add_le_add (Nat.mul_le_mul_left 6 size) time
    have h := Nat.add_le_add h (Nat.mul_le_mul_left s grow)
    have finish : 5 ≤ 5*B := by omega
    have all := Nat.add_le_add h finish
    have combine : 6*B+7*B+s*((7*m+1)*B)+5*B = (18+s*(7*m+1))*B := by ring
    rw [combine] at all
    exact all
  have total : 2*n+2+call+call+3+(5*n+7)+2 ≤ (2*(18+s*(7*m+1))+14)*B := by
    have twice := Nat.mul_le_mul_left 2 calls
    have base : 7*n+14 ≤ 14*B := by omega
    have all := Nat.add_le_add twice base
    have bound : 2*((18+s*(7*m+1))*B)+14*B = (2*(18+s*(7*m+1))+14)*B := by ring
    rw [bound] at all
    omega
  exact total

theorem field_time_exponential (G : Generator) (n : Nat) :
    2^(2*n)*roundTime G n ≤ 2^(fieldExponent G).eval n := by
  let e := (SATGeneratedDecisionTM.exponent G).eval (3*n+1)
  let C := fieldClockConstant G
  have grow := Nat.mul_le_mul_left (2^(2*n)) (round_bound G n)
  have c : C ≤ 2^C := (Nat.lt_two_pow_self (n := C)).le
  have enlarge := Nat.mul_le_mul_left (2^(2*n)) (Nat.mul_le_mul_right (2^n*2^e) c)
  have h := grow.trans enlarge
  change 2^(2*n)*roundTime G n ≤ 2^(2*n)*(2^C*(2^n*2^e)) at h
  have combined : 2^(2*n)*(2^C*(2^n*2^e)) = 2^(e+3*n+C) := by
    have calcExp : e+3*n+C = 2*n+(C+(n+e)) := by omega
    rw [calcExp,Nat.pow_add,Nat.pow_add,Nat.pow_add]
  have exp : (fieldExponent G).eval n = e+3*n+C := by
    simp [fieldExponent,e,C,Polynomial.eval_comp]
  rwa [exp,← combined]

/-- The physical all-pairs check for a single field, including every local
interpreter run, SAT search, counter transition, and stack cleanup, fits
one polynomial exponent in the raw instance length. -/
theorem run_field_exponential (G : Generator) {raw : List Bool} {I : ProgramRank.Instance}
    (parsed : ProgramRank.readInstance raw = some I) {header : RankHeaderTM.Header}
    (headed : RankHeaderTM.readHeader raw = some header) (i : Fin I.queries) :
    let pos := List.ofFn (I.signs.positive i)
    let neg := List.ofFn (I.signs.negative i)
    ∃ c : Cfg G, Nonempty (EvalsToInTime (machine G).step (start G header.circuits i.val pos neg)
      (some c) (2^(fieldExponent G).eval raw.length)) ∧ c.l = none ∧
      (accepted c = true ↔ ∀ p q : History i,
        LocalLE I.signs.graph i p q → ProgramRank.system G I i p → ProgramRank.system G I i q) := by
  obtain ⟨c,run,stop,correct⟩ := run_field_monotone G parsed headed i
  exact ⟨c,widen G run (field_time_exponential G raw.length),stop,correct⟩

end

end NPOracle.SATProgramFieldMonotoneTM
