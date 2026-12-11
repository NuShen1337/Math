import Theoretical.Circuits.KERelationCircuitMod
import Theoretical.Probability.FixedKeyConcentration

/-!
# Exact nearest-baseline comparison by NAND arithmetic

Unsigned words represent the three nonnegative sample counts. Both directions
of subtraction are present, and a comparison selects the nonnegative one.
Thus reversed or equal baselines and arbitrary (including bad) estimates are
covered. The strict final comparison implements the original false-on-ties rule.
Pins in this compositional layer are discharged by real NAND constant synthesis
at the raw-table boundary; integers and absolute values occur only in proofs.
-/
namespace NuSeal.CountExtractorCircuit
open NandArithmetic

/-- An absolute difference of unsigned words, with no ordering premise. -/
def absDifference {m w : Nat} (one : Fin m) (a b : Circuit m w) : Circuit m w :=
  Circuit.muxWords (Circuit.checkLE one a b)
    (Circuit.subWords one b a) (Circuit.subWords one a b)

@[simp] theorem absDifference_gates {m w : Nat} (one : Fin m)
    (a b : Circuit m w) :
    (absDifference one a b).gates = 3 * (a.gates + b.gates) + 68 * w := by
  simp [absDifference]
  omega

/-- Exact integer absolute distance, without modular wraparound in the selected branch. -/
theorem absDifference_value {m w : Nat} (one : Fin m) (a b : Circuit m w)
    (x : Fin m → Bool) (hone : x one = true) :
    (wordValue ((absDifference one a b).eval x) : Int) =
      |(wordValue (a.eval x) : Int) - (wordValue (b.eval x) : Int)| := by
  rw [absDifference, Circuit.eval_muxWords]
  have hs := Circuit.eval_checkLE one a b x hone
  by_cases h : wordValue (a.eval x) ≤ wordValue (b.eval x)
  · rw [ite_eq_left (hs.mpr h), Circuit.subWords_value one b a x hone h,
      Int.ofNat_sub h, abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast h))]
    omega
  · have hh : (Circuit.checkLE one a b).eval x 0 = false :=
      Bool.eq_false_iff.mpr (fun ht => h (hs.mp ht))
    simp only [hh, Bool.false_eq_true, ite_false]
    have h' : wordValue (b.eval x) ≤ wordValue (a.eval x) := by omega
    rw [Circuit.subWords_value one a b x hone h', Int.ofNat_sub h',
      abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h'))]

/-- Original field order: baseline zero, baseline one, then the probe. -/
def nearestWords {m w : Nat} (one : Fin m) (zeroCount oneCount probeCount : Circuit m w) :
    Circuit m 1 :=
  (Circuit.checkLE one (absDifference one probeCount zeroCount)
    (absDifference one probeCount oneCount)).comp Circuit.not

@[simp] theorem nearestWords_gates {m w : Nat} (one : Fin m)
    (zeroCount oneCount probeCount : Circuit m w) :
    (nearestWords one zeroCount oneCount probeCount).gates =
      3 * zeroCount.gates + 3 * oneCount.gates + 6 * probeCount.gates + 156 * w + 1 := by
  simp [nearestWords]
  omega

/-- The NAND output agrees with the exact original integer rule on all word triples. -/
theorem nearestWords_eval {m w : Nat} (one : Fin m)
    (zeroCount oneCount probeCount : Circuit m w) (x : Fin m → Bool)
    (hone : x one = true) :
    (nearestWords one zeroCount oneCount probeCount).eval x 0 =
      nearestBaselineCounts (wordValue (zeroCount.eval x))
        (wordValue (oneCount.eval x)) (wordValue (probeCount.eval x)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [nearestWords, Circuit.eval_comp, Circuit.eval_not, Bool.not_eq_true',
    Bool.eq_false_iff,
    nearestBaselineCounts, decide_eq_true_eq]
  have hzero := absDifference_value one probeCount zeroCount x hone
  have hone' := absDifference_value one probeCount oneCount x hone
  rw [← hzero, ← hone']
  simp only [ne_eq, Circuit.eval_checkLE one (absDifference one probeCount zeroCount)
    (absDifference one probeCount oneCount) x hone]
  omega

end NuSeal.CountExtractorCircuit
