import Theoretical.Compiler.CompilerTagCircuit
import Theoretical.Circuits.NandMachineFamilyResources

/-!
# Ordinary-bit population-count predicates for exact syntax compaction

The input word is dynamic. Every gate of these circuits is fixed by the public
length and coordinate bounds. The implementation uses ripple-addition DAGs,
never a truth table over all input words.
-/
namespace NuSeal.SourceProgramSerialization
open NandArithmetic
open scoped BigOperators

/-- Number of false bits strictly before a public position. -/
def falseBefore {n : Nat} (x : Fin n → Bool) (stop : Nat) : Nat :=
  ∑ i : Fin n, if i.val < stop ∧ x i = false then 1 else 0

theorem falseBefore_le {n : Nat} (x : Fin n → Bool) (stop : Nat) :
    falseBefore x stop ≤ n := by
  unfold falseBefore
  calc
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
    _ = n := by simp

@[simp] theorem falseBefore_zero {n : Nat} (x : Fin n → Bool) :
    falseBefore x 0 = 0 := by simp [falseBefore]

theorem falseBefore_succ {n : Nat} (x : Fin n → Bool) (q : Fin n) :
    falseBefore x (q.val+1) = falseBefore x q.val + (if x q then 0 else 1) := by
  calc
    _ = falseBefore x q.val +
        ∑ i : Fin n, if i = q then (if x q then 0 else 1) else 0 := by
      unfold falseBefore
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = q
      · subst i
        cases hx : x q <;> simp []
      · have hv : i.val ≠ q.val := fun h => hi (Fin.ext h)
        by_cases hl : i.val < q.val
        · have hl' : i.val < q.val+1 := by omega
          cases hx : x i <;> simp [hi, hl, hl']
        · have hl' : ¬ i.val < q.val+1 := by omega
          simp [hi, hl, hl']
    _ = _ := by simp

@[simp] theorem falseBefore_all {n : Nat} (x : Fin n → Bool) :
    falseBefore x n = ∑ i : Fin n, if x i then 0 else 1 := by
  unfold falseBefore
  apply Finset.sum_congr rfl
  intro i _
  cases hx : x i <;> simp [i.isLt]

/-- One public-coordinate-filtered negation. -/
def falseBitCircuit (n stop : Nat) (i : Fin n) : Circuit (n+2) 1 :=
  if i.val < stop then Circuit.not.relabel (fun _ => i.castAdd 2)
  else Circuit.select (fun _ => KESelectorCircuit.zero n)

theorem falseBitCircuit_eval {n : Nat} (stop : Nat) (i : Fin n) (x : Fin n → Bool) :
    (falseBitCircuit n stop i).eval (KESelectorCircuit.pinned x) 0 =
      decide (i.val < stop ∧ x i = false) := by
  by_cases hi : i.val < stop
  · cases hx : x i <;> simp [falseBitCircuit, hi, hx, Function.comp_def]
  · simp [falseBitCircuit, hi]

theorem falseBitCircuit_gates_le (n stop : Nat) (i : Fin n) :
    (falseBitCircuit n stop i).gates ≤ 1 := by
  unfold falseBitCircuit
  split_ifs <;> simp

def falseCountCircuit (n stop : Nat) : Circuit (n+2) n :=
  CompilerTagCircuit.countCircuit (KESelectorCircuit.zero n) (falseBitCircuit n stop)

theorem falseCountCircuit_value {n : Nat} (stop : Nat) (x : Fin n → Bool) :
    wordValue ((falseCountCircuit n stop).eval (KESelectorCircuit.pinned x)) =
      falseBefore x stop := by
  rw [falseCountCircuit, CompilerTagCircuit.countCircuit_value _ _ _
    (KESelectorCircuit.pinned_zero x)]
  simp only [falseBitCircuit_eval, bitValue, decide_eq_true_eq, falseBefore]

theorem falseCountCircuit_gates_le (n stop : Nat) :
    (falseCountCircuit n stop).gates ≤ n + 19*n^2 := by
  rw [falseCountCircuit, CompilerTagCircuit.countCircuit_gates]
  have hs : (∑ i : Fin n, (falseBitCircuit n stop i).gates) ≤ n := by
    calc
      _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (fun i _ => falseBitCircuit_gates_le n stop i)
      _ = n := by simp
  have ht : n * (n-1) / 2 ≤ n^2 :=
    (Nat.div_le_self _ _).trans (by
      simpa [pow_two] using Nat.mul_le_mul_left n (Nat.sub_le n 1))
  omega

/-- Compare an actually counted prefix with a public candidate offset. -/
def falseCountEqCircuit (n stop : Nat) (k : Fin (n+1)) : Circuit (n+2) 1 :=
  Circuit.checkEQ (KESelectorCircuit.one n) (falseCountCircuit n stop)
    (Circuit.constWord (KESelectorCircuit.one n) n k.val)

theorem falseCountEqCircuit_eval {n : Nat} (stop : Nat) (k : Fin (n+1))
    (x : Fin n → Bool) :
    (falseCountEqCircuit n stop k).eval (KESelectorCircuit.pinned x) 0 =
      decide (falseBefore x stop = k.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [falseCountEqCircuit, Circuit.eval_checkEQ _ _ _ _ (KESelectorCircuit.pinned_one x),
    falseCountCircuit_value, Circuit.constWord_value _ _ _ _ (KESelectorCircuit.pinned_one x)]
  · simp
  · exact (Nat.lt_succ_iff.mp k.isLt).trans_lt (Nat.lt_two_pow_self)

def falseCountEqBound (n : Nat) : Nat := 38*n^2 + 42*n + 4

theorem falseCountEqCircuit_gates_le (n stop : Nat) (k : Fin (n+1)) :
    (falseCountEqCircuit n stop k).gates ≤ falseCountEqBound n := by
  simp only [falseCountEqCircuit, Circuit.gates_checkEQ, Circuit.gates_constWord]
  have h := falseCountCircuit_gates_le n stop
  unfold falseCountEqBound
  omega

/-- A public-length disjunction of explicitly given NAND subgraphs. -/
def anyCircuit {m : Nat} (zero : Fin m) :
    {k : Nat} → (Fin k → Circuit m 1) → Circuit m 1
  | 0, _ => Circuit.select (fun _ => zero)
  | k+1, cs => ((anyCircuit zero (fun i => cs i.castSucc)).fanout
      (cs (Fin.last k))).comp Circuit.or

theorem anyCircuit_eval {m k : Nat} (zero : Fin m) (cs : Fin k → Circuit m 1)
    (x : Fin m → Bool) (hz : x zero = false) :
    (anyCircuit zero cs).eval x 0 = true ↔ ∃ i, (cs i).eval x 0 = true := by
  induction k with
  | zero => simp [anyCircuit, hz]
  | succ k ih =>
    simp only [anyCircuit, Circuit.eval_comp, Circuit.eval_or, Circuit.eval_fanout]
    change ((anyCircuit zero (fun i => cs i.castSucc)).eval x 0 ||
      (cs (Fin.last k)).eval x 0) = true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi⟩ | hl)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last k, hl⟩
    · rintro ⟨i, hi⟩
      exact Fin.lastCases (fun h => Or.inr h)
        (fun j h => Or.inl ⟨j, h⟩) i hi

@[simp] theorem anyCircuit_gates {m k : Nat} (zero : Fin m)
    (cs : Fin k → Circuit m 1) :
    (anyCircuit zero cs).gates = (∑ i, (cs i).gates) + 3*k := by
  induction k with
  | zero => simp [anyCircuit]
  | succ k ih => simp [anyCircuit, ih, Fin.sum_univ_castSucc]; omega

/-- Public-choice guards cause no runtime branch and cost no gates when false. -/
def guardedCircuit {m : Nat} (zero : Fin m) (guard : Bool) (c : Circuit m 1) :
    Circuit m 1 := if guard then c else Circuit.select (fun _ => zero)

theorem guardedCircuit_eval {m : Nat} (zero : Fin m) (guard : Bool)
    (c : Circuit m 1) (x : Fin m → Bool) (hz : x zero = false) :
    (guardedCircuit zero guard c).eval x 0 = (guard && c.eval x 0) := by
  cases guard <;> simp [guardedCircuit, hz]

theorem guardedCircuit_gates_le {m : Nat} (zero : Fin m) (guard : Bool)
    (c : Circuit m 1) : (guardedCircuit zero guard c).gates ≤ c.gates := by
  cases guard <;> simp [guardedCircuit]

end NuSeal.SourceProgramSerialization
