import Theoretical.Machines.SAT.SATWitnessVerificationTM
import Theoretical.Rank.ActualRankEncoding

namespace NPOracle.SATWitnessVerificationTM

open ThresholdEncoding

/-- The single-gate adapter preserves both syntax failure and the exact
suffix after the original formula. In particular, a successful prefix
parse does not consume trailing bits. -/
theorem read_formula_as_circuit (n : Nat) (formula : List Bool) :
    ActualRankEncoding.readCircuit n (unary 1 ++ unary n ++ formula) =
      (readFormula n formula.length formula).map fun (p,tail) => (BooleanCircuit.ofFormula p,tail) := by
  have wire : n < n + 1 := Nat.lt_succ_self n
  simp only [ActualRankEncoding.readCircuit,List.append_assoc,readUnary_encode,bind,Option.bind_some,
    dite_eq_left wire,ActualRankEncoding.readFields]
  cases parsed : readFormula n formula.length formula with
  | none => rfl
  | some pair =>
    obtain ⟨p,tail⟩ := pair
    simp only [Option.bind_some, Option.pure_def, Option.map_some]
    congr 1
    congr 1
    unfold BooleanCircuit.ofFormula
    congr 1
    funext i
    have z : i = 0 := Fin.eq_zero i
    subst i
    rfl

end NPOracle.SATWitnessVerificationTM
