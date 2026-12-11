import Theoretical.Hierarchy.Field.BinaryResidueCheckerModel
import Theoretical.Hierarchy.Field.BinaryResidueInterpolation

open scoped BigOperators Polynomial
open Polynomial

namespace NPOracle.BinaryResidue

open BinaryIrreducible LocalArithmetization

private theorem quotient_sum_booleans {h : Nat} (modulus : Coefficients h) (arity : Nat)
    (term : (Fin arity → Bool) → Coefficients h) :
    quotientValue modulus (sumBooleanCodes arity term) = ∑ v : Fin arity → Bool, quotientValue modulus (term v) := by
  induction arity with
  | zero =>
    have : Unique (Fin 0 → Bool) := ⟨⟨Fin.elim0⟩, fun _ => funext fun i => i.elim0⟩
    rw [sumBooleanCodes, Fintype.sum_unique]
    exact congrArg (fun v => quotientValue modulus (term v)) (Subsingleton.elim _ _)
  | succ arity ih =>
    rw [sumBooleanCodes, quotient_add, ih, ih]
    let e := Fin.consEquiv (fun _ : Fin (arity + 1) => Bool)
    rw [← Equiv.sum_comp e (fun v => quotientValue modulus (term v)), Fintype.sum_prod_type, Fintype.sum_bool]
    exact add_comm _ _

theorem quotient_local_value {h arity : Nat} (hh : 0 < h) (modulus : Coefficients h)
    (accepts : (Fin arity → Bool) → Bool) (values : Fin arity → Coefficients h) :
    quotientValue modulus (localValueCode modulus accepts values) =
      localExtension accepts (fun i => quotientValue modulus (values i)) := by
  rw [localValueCode, quotient_sum_booleans, localExtension]
  apply Finset.sum_congr rfl
  intro v _
  split
  · rw [quotient_product_codes hh, List.map_ofFn, List.prod_ofFn]
    apply Finset.prod_congr rfl
    intro i _
    cases hi : v i with
    | false => simp [hi, quotient_subtract, quotient_one hh]
    | true => simp [hi]
  · exact quotient_zero modulus

/-- The executable terminal check evaluates exactly the same constraint
product as the arithmetized oracle model. -/
theorem quotient_trace_code {h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    (cs : List Constraint) (history : List (Coefficients h)) :
    quotientValue modulus (traceCode modulus cs history) = traceValue cs (history.map (quotientValue modulus)) := by
  rw [traceCode, quotient_product_codes hh, List.map_map, traceValue]
  congr 1
  apply List.map_congr_left
  intro c _
  rw [Function.comp_apply, quotient_local_value hh, gateValue]
  congr 1
  funext i
  rw [List.getElem?_map]
  cases history[c.wire i]? <;> simp [quotient_zero]

private theorem equal_codes_eq {h : Nat} (modulus a b : Coefficients h) [DecidableEq (Residue modulus)] :
    equalCodes a b = decide (quotientValue modulus a = quotientValue modulus b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [equalCodes, List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    id_eq, decide_eq_true_eq]
  exact ⟨fun he => congrArg (quotientValue modulus) (funext he),
    fun he i => congrFun ((quotient_value_bijective modulus).injective he) i⟩

/-- The runnable checker agrees on every tape, for every supplied sample
response, with the corresponding model sum-check computation. -/
theorem passes_samples_eq {h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (cs : List Constraint) (nodes : Fin (degreeBound cs + 1) → Coefficients h)
    (provide : List (Coefficients h) → Nat → Fin (degreeBound cs + 1) → Coefficients h)
    (decode : Residue modulus → Coefficients h) (hdecode : ∀ x, decode (quotientValue modulus x) = x)
    (history : List (Coefficients h)) (r : Nat) (tape : Fin r → Coefficients h) (claim : Coefficients h) :
    passesSamples modulus cs nodes provide history tape claim =
      SumCheck.passes (traceValue cs) (sampleProver modulus cs nodes provide decode (history.length + r))
        (degreeBound cs) (history.map (quotientValue modulus)) (fun i => quotientValue modulus (tape i))
        (quotientValue modulus claim) := by
  induction r generalizing history claim with
  | zero =>
    rw [passesSamples, SumCheck.passes, equal_codes_eq modulus, quotient_trace_code hh]
  | succ r ih =>
    let eval := interpolateValue modulus nodes (provide history r)
    let prover := sampleProver modulus cs nodes provide decode (history.length + (r + 1))
    let past := history.map (quotientValue modulus)
    have hremain : history.length + (r + 1) - (history.length + 1) = r := by omega
    have hhist : past.map decode = history := by simp [past, List.map_map, Function.comp_def, hdecode]
    have hpoly : prover past = sampleInterpolation (fun i => quotientValue modulus (nodes i))
        (fun i => quotientValue modulus (provide history r i)) := by
      simp [prover, sampleProver, past, hhist, hremain]
    have hdegree : (prover past).natDegree ≤ degreeBound cs := by
      rw [hpoly]
      exact sample_interpolation_degree _ _
    have hp (point : Coefficients h) : quotientValue modulus (eval point) =
        (prover past).eval (quotientValue modulus point) := by
      rw [hpoly]
      exact quotient_interpolate_value hh modulus nodes (provide history r) point
    rw [passesSamples, SumCheck.passes]
    change (equalCodes (add (eval (fun _ => 0)) (eval (oneCoeffs h))) claim && _) =
      (decide ((prover past).natDegree ≤ _) && decide ((prover past).eval 0 + (prover past).eval 1 = _) && _)
    rw [equal_codes_eq modulus, quotient_add, hp, hp, quotient_zero, quotient_one hh]
    simp only [hdegree, decide_true, Bool.true_and]
    congr 1
    specialize ih (history ++ [tape 0]) (fun i => tape i.succ) (eval (tape 0))
    have hlen : (history ++ [tape 0]).length + r = history.length + (r + 1) := by simp; omega
    simpa only [hlen, List.map_append, List.map_cons, List.map_nil, hp] using ih

end NPOracle.BinaryResidue
