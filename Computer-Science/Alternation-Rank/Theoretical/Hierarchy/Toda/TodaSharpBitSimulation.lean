import Theoretical.Hierarchy.Toda.TodaSharpBitInput
import Theoretical.Hierarchy.Toda.TodaSecondLevel

namespace NPOracle.TodaExistential.Timed.CountAccess

open BitEmit BitOracleTime BitOracleReplay BitQuerySubstitution ThresholdEncoding SATQueryCertificate
  RawSATBatch BinaryResidue Polynomial BitOracleCount
open BitOracleRepeat (growth)

variable (cut : Nat) (p time : Polynomial Nat) (M : Machine)

noncomputable def result (q xs : List Bool) :=
  fallback cut q || (use cut q && (decode xs).testBit (index q))

theorem correct (q xs : List Bool) (h : decode xs = TodaCountLift.exactCount (source cut q)) :
    result cut q xs = characteristic (bit TodaCountLift.exactCount) q := by
  rw [bit_eq,result,h]
  by_cases small : (argument q).length < cut
  · simp [fallback,use,small,Nat.not_le_of_lt small]
  · simp [fallback,use,source,small,Nat.le_of_not_gt small]

noncomputable def cost :=
  let m := cap cut
  let t := time.comp m
  2 * X + t + (m + 1 + m + coins cut p) + t * C (growth M) + 7

theorem process (a : Inputs cut p) (xs : List Bool)
    (h : Returns M answerBit (data cut p a) xs (time.eval (source cut a.1).length)) :
    Returns (CountDigit.dispatch M) answerBit (prepared cut p a) [result cut a.1 xs]
      ((cost cut p time M).eval a.1.length) := by
  refine (CountDigit.dispatch_run M answerBit (index a.1) (use cut a.1) (fallback cut a.1) h).weaken ?_
  have hi := index_le a.1
  have m := (range_source cut a.1).2
  have ht : time.eval (source cut a.1).length ≤ time.eval ((cap cut).eval a.1.length) :=
    nat_polynomial_eval_monotone time m
  have hp := enough cut p a.1
  have mul := Nat.mul_le_mul_right (growth M) ht
  simp only [data,beforeInput,frame,List.length_append,unary_length,List.length_ofFn,cost,eval_add,
    eval_comp,eval_mul,eval_C,eval_X,eval_one,eval_ofNat]
  omega

/-- Indexing a bit does not require an exact-count guarantee on short
inputs. The compiler redirects those calls and uses a finite table.
For every longer input the only possible error is an incorrect integer. -/
theorem count_bpp (h : EventuallyCount) : BPPWithSAT (bit TodaCountLift.exactCount) := by
  obtain ⟨n,A,c,t,works⟩ := h
  choose out run err using fun q => works (source n q) (range_source n q).1
  let xs := fun a : Inputs n c => out a.1 (padCoinPrefix (enough n c a.1) a.2)
  let ans := fun a : Inputs n c => result n a.1 (xs a)
  have len (a : Inputs n c) :
      (original n c a).length = (X + 1 + X + coins n c : Polynomial Nat).eval a.1.length := by
    simp only [original,beforeInput,frame,List.length_append,unary_length,List.length_ofFn,eval_add,
      eval_X,eval_one]
  have comp (a : Inputs n c) : Returns (CountDigit.dispatch A) answerBit
      (prepared n c a) [ans a] ((cost n c t A).eval a.1.length) :=
    process n c t A a (xs a) (run a.1 (padCoinPrefix (enough n c a.1) a.2))
  obtain ⟨B,clock,hB⟩ := (writer n c).thenOracle (n := fun a => a.1.length)
    (z := fun a => [ans a]) _ _ len comp
  refine ⟨B,coins n c,clock,fun q => ⟨fun r => ans ⟨q,r⟩,fun r => hB ⟨q,r⟩,?_⟩⟩
  have padded := RandomQuery.prefix_bound (enough n c q) _ 3 (err q)
  refine (Nat.mul_le_mul_left 3 (eventCount_mono ?_)).trans padded
  intro r bad ok
  exact bad (correct n q (xs ⟨q,r⟩) ok)

end NPOracle.TodaExistential.Timed.CountAccess
