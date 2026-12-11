import Theoretical.Recovery.CountExtractorCircuitCount
import Theoretical.Recovery.CountExtractorCircuitDistance
import Theoretical.Circuits.KESelectorCircuit

/-!
# The actual count extractor as a polynomial NAND circuit

The input contains the complete `(length + 2) × n` Boolean sample table,
flattened by the canonical finite-product equivalence. Its field order is
baseline zero, baseline one, then witness probes. Three NAND gates synthesize
both constants from the first genuine sample, whose value is unrestricted.
Every table is covered, including equal or reversed baselines and arbitrarily
bad estimates. There is no probabilistic or semantic-good premise.

This fixed-size construction has a closed polynomial gate count. Code generation
is a public-parameter/nonuniform compilation boundary, not a proved uniform
compiler running inside the machine or a complete QPT reduction.
-/
namespace NuSeal.CountExtractorCircuit
open NandArithmetic

abbrev inputs (length n : Nat) := (length + 2) * n

/-- Canonical row-major index: two baselines followed by all witness probes. -/
def sampleSlot {length n : Nat} (row : Fin (length + 2)) (sample : Fin n) :
    Fin (inputs length n) := finProdFinEquiv (row, sample)

@[simp] theorem sampleSlot_val {length n : Nat} (row : Fin (length + 2)) (sample : Fin n) :
    (sampleSlot row sample).val = row.val * n + sample.val := by
  simp [sampleSlot, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

/-- Bijection-based flattening consumes each original sample exactly once. -/
def flatten {length n : Nat} (samples : Fin (length + 2) → Fin n → Bool) :
    Fin (inputs length n) → Bool := fun i =>
  let pair : Fin (length + 2) × Fin n := finProdFinEquiv.symm i
  samples pair.1 pair.2

def unflatten {length n : Nat} (x : Fin (inputs length n) → Bool) :
    Fin (length + 2) → Fin n → Bool := fun row sample => x (sampleSlot row sample)

@[simp] theorem flatten_sampleSlot {length n : Nat}
    (samples : Fin (length + 2) → Fin n → Bool) (row : Fin (length + 2)) (sample : Fin n) :
    flatten samples (sampleSlot row sample) = samples row sample := by
  simp [flatten, sampleSlot]

@[simp] theorem unflatten_flatten {length n : Nat}
    (samples : Fin (length + 2) → Fin n → Bool) : unflatten (flatten samples) = samples := by
  funext row sample
  exact flatten_sampleSlot samples row sample

@[simp] theorem flatten_unflatten {length n : Nat} (x : Fin (inputs length n) → Bool) :
    flatten (unflatten x) = x := by
  funext i
  change x (finProdFinEquiv (finProdFinEquiv.symm i)) = x i
  rw [Equiv.apply_symm_apply]

/-- The complete table and raw vector are genuinely equivalent finite input spaces. -/
def tableEquiv (length n : Nat) :
    (Fin (length + 2) → Fin n → Bool) ≃ (Fin (inputs length n) → Bool) where
  toFun := flatten
  invFun := unflatten
  left_inv := unflatten_flatten
  right_inv := flatten_unflatten

/-- A real input bit, available precisely when the actual sample count is positive. -/
def seed (length n : Nat) (hn : 0 < n) : Fin (inputs length n) :=
  sampleSlot (baselineZero length) ⟨0, hn⟩

/-- One row's exact count in n+1 bits. The internal zero is synthesized below. -/
def rowCount (length n : Nat) (row : Fin (length + 2)) :
    Circuit (inputs length n + 2) (n + 1) :=
  Circuit.countWord (KESelectorCircuit.zero (inputs length n))
    (fun sample : Fin n => (sampleSlot row sample).castAdd 2)

theorem rowCount_value (length n : Nat) (row : Fin (length + 2))
    (x : Fin (inputs length n) → Bool) :
    (wordValue ((rowCount length n row).eval (KESelectorCircuit.pinned x)) : Int) =
      acceptanceCount (unflatten x row) := by
  rw [rowCount, Circuit.countWord_acceptanceCount _ _ _ (KESelectorCircuit.pinned_zero x)]
  congr 1
  funext i
  simp [unflatten]

/-- Even an all-accepting row has at most n successes. -/
theorem rowCount_le (length n : Nat) (row : Fin (length + 2))
    (x : Fin (inputs length n) → Bool) :
    wordValue ((rowCount length n row).eval (KESelectorCircuit.pinned x)) ≤ n := by
  rw [rowCount, Circuit.countWord_value _ _ _ (KESelectorCircuit.pinned_zero x)]
  calc
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (fun i _ => by
      cases KESelectorCircuit.pinned x ((sampleSlot row i).castAdd 2) <;> decide)
    _ = n := by simp

/-- Every row fits, and the width grows only linearly with n. -/
theorem rowCount_nooverflow (length n : Nat) (row : Fin (length + 2))
    (x : Fin (inputs length n) → Bool) :
    wordValue ((rowCount length n row).eval (KESelectorCircuit.pinned x)) < 2 ^ (n + 1) :=
  lt_of_le_of_lt (rowCount_le length n row x)
    (lt_trans (Nat.lt_succ_self n) (Nat.lt_two_pow_self (n := n + 1)))

theorem rowCount_gates (length n : Nat) (row : Fin (length + 2)) :
    2 * (rowCount length n row).gates = 19 * n * (n + 1) :=
  Circuit.gates_countWord_exact _ _

/-- Internal all-probe graph, with the original zero/one/probe field ordering. -/
def pinnedCircuit (length n : Nat) : Circuit (inputs length n + 2) length :=
  Circuit.bundle (fun j : Fin length =>
    nearestWords (KESelectorCircuit.one (inputs length n))
      (rowCount length n (baselineZero length))
      (rowCount length n (baselineOne length)) (rowCount length n (witnessProbe j)))

theorem pinnedCircuit_eval (length n : Nat) (x : Fin (inputs length n) → Bool) :
    (pinnedCircuit length n).eval (KESelectorCircuit.pinned x) = countExtractor (unflatten x) := by
  funext j
  rw [pinnedCircuit, Circuit.eval_bundle, nearestWords_eval _ _ _ _ _ (KESelectorCircuit.pinned_one x)]
  simp only [rowCount_value, countExtractor]

/-- A raw-table NAND graph with no pre-pinned input, oracle or integer opcode. -/
def circuit (length n : Nat) (hn : 0 < n) : Circuit (inputs length n) length :=
  ((Circuit.select id).fanout (KESelectorCircuit.constants (seed length n hn))).comp
    (pinnedCircuit length n)

/-- Unconditional all-input refinement of the exact existing count extractor. -/
theorem circuit_eval (length n : Nat) (hn : 0 < n) (x : Fin (inputs length n) → Bool) :
    (circuit length n hn).eval x = countExtractor (unflatten x) := by
  simp only [circuit, Circuit.eval_comp, Circuit.eval_fanout, Circuit.eval_select,
    Function.comp_id, KESelectorCircuit.constants_eval]
  exact pinnedCircuit_eval length n x

/-- Exact refinement on each unmodified original sample table. -/
theorem circuit_flatten_eval (length n : Nat) (hn : 0 < n)
    (samples : Fin (length + 2) → Fin n → Bool) :
    (circuit length n hn).eval (flatten samples) = countExtractor samples := by
  rw [circuit_eval, unflatten_flatten]

/-- All coefficients and degrees are explicit; no exponential truth-table compilation. -/
def gateBudget (length n : Nat) : Nat :=
  3 + length * (114 * n * (n + 1) + 156 * (n + 1) + 1)

@[simp] theorem circuit_gates (length n : Nat) (hn : 0 < n) :
    (circuit length n hn).gates = gateBudget length n := by
  simp only [circuit, Circuit.gates_comp, Circuit.gates_fanout,
    Circuit.gates_select, KESelectorCircuit.constants_gates, Nat.zero_add,
    pinnedCircuit, Circuit.gates_bundle, nearestWords_gates]
  have h (j : Fin length) :
      3 * (rowCount length n (baselineZero length)).gates +
        3 * (rowCount length n (baselineOne length)).gates +
        6 * (rowCount length n (witnessProbe j)).gates + 156 * (n + 1) + 1 =
      114 * n * (n + 1) + 156 * (n + 1) + 1 := by
    have hz := rowCount_gates length n (baselineZero length)
    have ho := rowCount_gates length n (baselineOne length)
    have hp := rowCount_gates length n (witnessProbe j)
    nlinarith
  simp_rw [h]
  simp [gateBudget]

end NuSeal.CountExtractorCircuit
