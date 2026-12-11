import Theoretical.Machines.Core.StaticParityWorkModel
import Theoretical.Machines.Core.StaticParity

namespace NPOracle.StaticParity

open AdaptiveParityFlatten

theorem evaluate_work_result {q width : Nat} (verify : Fin q → Transcript width → Bool × Nat) (output : Transcript q → Bool)
    (witness : Transcript (arity q width)) :
    (evaluateWork verify output witness).1 = verifier (fun i w => (verify i w).1) output witness := by
  have h (i : Fin q) (guess : Bool) (block : Bool × Transcript width) :
      (if block.1 then verify i block.2 else (!guess && (List.ofFn block.2).all (!·), 0)).1 =
        blockCheck (fun w => (verify i w).1) guess block := by
    cases h : block.1 <;> simp [h, blockCheck]
  simp only [evaluateWork, verifier, program, checkBits, h]

theorem evaluate_work_bound {q width : Nat} (verify : Fin q → Transcript width → Bool × Nat) (output : Transcript q → Bool)
    (witness : Transcript (arity q width)) (bound : Nat) (hverify : ∀ i w, (verify i w).2 ≤ bound) :
    (evaluateWork verify output witness).2 ≤ q * bound := by
  let data := decode (fun pos => witness (positionEquiv q width pos))
  have h (i : Fin q) : (if (data.2 i).1 then verify i (data.2 i).2
      else (!data.1 i && (List.ofFn (data.2 i).2).all (!·), 0)).2 ≤ bound := by
    cases (data.2 i).1 <;> simp [hverify]
  change (∑ i, (if (data.2 i).1 then verify i (data.2 i).2
      else (!data.1 i && (List.ofFn (data.2 i).2).all (!·), 0)).2) ≤ q * bound
  calc
    _ ≤ ∑ _ : Fin q, bound := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

end NPOracle.StaticParity
