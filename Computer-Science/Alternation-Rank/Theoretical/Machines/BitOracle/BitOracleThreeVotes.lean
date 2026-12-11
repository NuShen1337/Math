import Theoretical.Machines.BitOracle.BitOracleTripleCount

namespace NPOracle.BitOracleRepeat

open BitOracleTime BitOracleReplay RawSATBatch Polynomial

private theorem cubic (a n f : Nat) (h : 8*a ≤ 3*n)
    (eq : f + 2 * a^3 = 3 * a^2 * n) : 3 * f ≤ n^3 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  have bound : 81*a^2*(3*n) ≤ (3*n)^3 + 162*a^3 := by
    rw [hd]
    ring_nf
    omega
  ring_nf at bound eq ⊢
  omega

/-- Among three independent repetitions there are three ways to have
two errors. The all-error outcome is counted three times in that sum. -/
theorem three_votes {w : Nat} (out : Transcript w → Bool) (truth : Bool)
    (h : 8 * eventCount (Transcript w) (fun t => out t ≠ truth) ≤ 3 * Fintype.card (Transcript w)) :
    3 * eventCount (Fin 3 → Transcript w) (fun ts => majorityVote out ts ≠ truth) ≤
      Fintype.card (Fin 3 → Transcript w) := by
  rw [Fintype.card_fun,Fintype.card_fin]
  exact cubic _ _ _ h (three_votes_eq out truth)

/-- Three calls on disjoint coin blocks restore the usual one-third
error guarantee after outer and inner errors of 1/3 and 1/24. -/
theorem restore_third (language : List Bool → Prop)
    (h : ∃ (M : Machine) (p time : Polynomial Nat), ∀ word : List Bool,
      ∃ out : Transcript (p.eval word.length) → Bool,
        (∀ tape, DecidesOn M answerBit (beforeInput word tape) (time.eval word.length) (out tape)) ∧
        8 * eventCount (Transcript (p.eval word.length)) (fun t => out t ≠ characteristic language word) ≤
          3 * Fintype.card (Transcript (p.eval word.length))) : BPPWithSAT language := by
  obtain ⟨M,p,time,hM⟩ := h
  refine ⟨machine M p (C 3), C 3*p,clock M p (C 3) time,fun word => ?_⟩
  obtain ⟨out,ran,err⟩ := hM word
  rw [eval_mul,eval_C]
  let e := splitTapes (copies := 3) (coins := p.eval word.length)
  refine ⟨fun tape => majorityVote out (e tape),?_,?_⟩
  · have run := run_tape M p (C 3) answerBit time word out ran
    rw [eval_C] at run
    exact run
  · let bad := fun ts : Fin 3 → Transcript (p.eval word.length) => majorityVote out ts ≠ characteristic language word
    have same : eventCount _ (fun tape => bad (e tape)) = eventCount _ bad := by
      rw [eventCount_card,eventCount_card,Nat.card_congr (e.subtypeEquivOfSubtype (p := bad))]
    change 3 * eventCount _ (fun tape => bad (e tape)) ≤ Fintype.card (Transcript (3*p.eval word.length))
    rw [same,Fintype.card_congr e]
    exact three_votes out _ err

end NPOracle.BitOracleRepeat
