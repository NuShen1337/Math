import Theoretical.Machines.BitOracle.BitOracleAmplification
import Mathlib.Tactic.FinCases

namespace NPOracle.BitOracleRepeat

open BitOracleTime BitOracleReplay RawSATBatch Polynomial

private def triples (Ω : Type) : Ω × Ω × Ω ≃ (Fin 3 → Ω) where
  toFun t := fun | 0 => t.1 | 1 => t.2.1 | _ => t.2.2
  invFun f := (f 0,f 1,f 2)
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

private theorem sum_errors {Ω : Type} [Fintype Ω] (P : Ω → Prop) :
    (∑ x, indicator (P x) (1 : Nat)) = eventCount Ω P := by
  classical
  unfold indicator eventCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- The exact error count, before any bound on the input error is
imposed. The diagonal term corrects triple counting. -/
theorem three_votes_eq {w : Nat} (out : Transcript w → Bool) (truth : Bool) :
    let e := eventCount (Transcript w) (fun t => out t ≠ truth)
    eventCount (Fin 3 → Transcript w) (fun ts => majorityVote out ts ≠ truth) + 2*e^3 =
      3*e^2*Fintype.card (Transcript w) := by
  let Ω := Transcript w
  let B := fun t : Ω => out t ≠ truth
  let e := fun t => indicator (B t) (1 : Nat)
  let wrong := fun ts : Fin 3 → Ω => majorityVote out ts ≠ truth
  let flip := fun t => indicator (wrong (triples Ω t)) (1 : Nat)
  have point (t : Ω × Ω × Ω) :
      flip t + 2 * e t.1 * e t.2.1 * e t.2.2 =
        e t.1 * e t.2.1 + e t.1 * e t.2.2 + e t.2.1 * e t.2.2 := by
    obtain ⟨a,b,c⟩ := t
    have votes : List.ofFn (fun i => out (triples Ω (a,b,c) i)) = [out a,out b,out c] := by
      rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
      rfl
    simp only [flip,wrong,majorityVote,votes,e,B]
    cases truth <;> cases out a <;> cases out b <;> cases out c <;> simp [indicator]
  have eq := Finset.sum_congr (rfl : (Finset.univ : Finset (Ω × Ω × Ω)) = Finset.univ)
    (fun t _ => point t)
  have totals : (∑ t, flip t) = eventCount (Fin 3 → Ω) wrong := by
    rw [← sum_errors,← Equiv.sum_comp (triples Ω)]
  have each : (∑ t, e t) = eventCount Ω B := sum_errors B
  rw [Finset.sum_add_distrib,totals] at eq
  simp only [Fintype.sum_prod_type,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,← Finset.mul_sum,← Finset.sum_mul,each] at eq
  change eventCount _ wrong + 2 * (eventCount Ω B)^3 =
    3 * (eventCount Ω B)^2 * Fintype.card Ω
  convert eq using 1 <;> ring

end NPOracle.BitOracleRepeat
