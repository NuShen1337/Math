import Theoretical.Source.SourceCircuitCompiler
import Theoretical.Transfer.MaskedSource

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Linear mask and polynomial affine-prefix NAND circuits

The public affine tape is compiled row by row. Each matrix coefficient selects
an input wire or the zero pin; the affine offset selects the parity seed pin.
No truth table or semantic-correctness field is part of the circuit data.
-/
set_option maxHeartbeats 2000000

namespace NuSeal.SourcePaddingCircuit
open NandArithmetic SourceEncoding
open scoped BigOperators

/-- The original raw word followed by the shared public zero and one pins. -/
def rawInputs {n : Nat} (x : Fin n → Bool) : Fin (n + 2) → Bool :=
  Fin.append x (fun i : Fin 2 => i.val == 1)

def zero (n : Nat) : Fin (n + 2) := (0 : Fin 2).natAdd n

def one (n : Nat) : Fin (n + 2) := (1 : Fin 2).natAdd n

@[simp] theorem rawInputs_zero {n : Nat} (x : Fin n → Bool) :
    rawInputs x (zero n) = false := by simp [rawInputs, zero]

@[simp] theorem rawInputs_one {n : Nat} (x : Fin n → Bool) :
    rawInputs x (one n) = true := by simp [rawInputs, one]

@[simp] theorem rawInputs_bit {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    rawInputs x (i.castAdd 2) = x i := by simp [rawInputs]

/-- Addition of binary field elements refines Boolean XOR. -/
theorem bitToBool_add (a b : ZMod 2) :
    bitToBool (a + b) = (bitToBool a ^^ bitToBool b) := by
  fin_cases a <;> fin_cases b <;> decide

@[simp] theorem bitToBool_zero : bitToBool (0 : ZMod 2) = false := by decide
@[simp] theorem bitToBool_one : bitToBool (1 : ZMod 2) = true := by decide

/-- A compile-time constant mask bit uses either one NOT or a direct wire. -/
def maskBit {n : Nat} (eta : BinaryWord n) (i : Fin n) : Circuit (n + 2) 1 :=
  if bitToBool (eta i) then Circuit.not.relabel (fun _ => i.castAdd 2)
  else Circuit.select (fun _ => i.castAdd 2)

@[simp] theorem maskBit_eval {n : Nat} (eta : BinaryWord n) (i : Fin n)
    (x : Fin (n + 2) → Bool) :
    (maskBit eta i).eval x 0 = (x (i.castAdd 2) ^^ bitToBool (eta i)) := by
  cases he : bitToBool (eta i) <;> simp [maskBit, he, Function.comp_def]

/-- The mask preserves both public pins and has the same number of inputs. -/
def maskCircuit {n : Nat} (eta : BinaryWord n) : Circuit (n + 2) (n + 2) :=
  (Circuit.bundle (maskBit eta)).fanout (Circuit.select (fun i : Fin 2 => i.natAdd n))

@[simp] theorem maskCircuit_eval {n : Nat} (eta u : BinaryWord n) :
    (maskCircuit eta).eval (rawInputs (fun i => bitToBool (u i))) =
      rawInputs (fun i => bitToBool ((u + eta) i)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [maskCircuit, rawInputs, bitToBool_add]
  · simp [maskCircuit, rawInputs, Function.comp_def]

/-- Exact cost is the Hamming weight of the fixed mask. -/
theorem maskCircuit_gates {n : Nat} (eta : BinaryWord n) :
    (maskCircuit eta).gates = ∑ i, if bitToBool (eta i) then 1 else 0 := by
  simp only [maskCircuit, Circuit.gates_fanout, Circuit.gates_bundle,
    Circuit.gates_select, Nat.add_zero]
  apply Finset.sum_congr rfl
  intro i _
  cases he : bitToBool (eta i) <;> simp [maskBit, he]

theorem maskCircuit_gates_le {n : Nat} (eta : BinaryWord n) :
    (maskCircuit eta).gates ≤ n := by
  rw [maskCircuit_gates]
  calc
    (∑ i, if bitToBool (eta i) then 1 else 0) ≤ ∑ _i : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro i _
      split <;> omega
    _ = n := by simp

/-- Fold XOR over explicitly constructed bits, retaining the seed wire. -/
def parityCircuit {m : Nat} (seed : Fin m) :
    {k : Nat} → (Fin k → Circuit m 1) → Circuit m 1
  | 0, _ => Circuit.select (fun _ => seed)
  | k + 1, cs =>
      ((parityCircuit seed (fun i => cs i.castSucc)).fanout (cs (Fin.last k))).comp
        Circuit.xor

/-- Boolean parity computes the corresponding sum over the binary field. -/
theorem parityCircuit_eval {m k : Nat} (seed : Fin m) (cs : Fin k → Circuit m 1)
    (x : Fin m → Bool) (b : ZMod 2) (v : Fin k → ZMod 2)
    (hb : x seed = bitToBool b) (hv : ∀ i, (cs i).eval x 0 = bitToBool (v i)) :
    (parityCircuit seed cs).eval x 0 = bitToBool (b + ∑ i, v i) := by
  induction k with
  | zero => simp [parityCircuit, hb]
  | succ k ih =>
    simp only [parityCircuit, Circuit.eval_comp, Circuit.eval_xor, Circuit.eval_fanout]
    change ((parityCircuit seed (fun i => cs i.castSucc)).eval x 0 ^^
      (cs (Fin.last k)).eval x 0) = _
    rw [ih (fun i => cs i.castSucc) (fun i => v i.castSucc)
      (fun i => hv i.castSucc), hv]
    rw [← bitToBool_add, Fin.sum_univ_castSucc, add_assoc]

@[simp] theorem parityCircuit_gates {m k : Nat} (seed : Fin m)
    (cs : Fin k → Circuit m 1) :
    (parityCircuit seed cs).gates = (∑ i, (cs i).gates) + 4 * k := by
  induction k with
  | zero => simp [parityCircuit]
  | succ k ih => simp [parityCircuit, ih, Fin.sum_univ_castSucc]; omega

/-- The affine row's compile-time offset selects a public seed pin. -/
def rowSeed {n : Nat} (b : ZMod 2) : Fin (n + 2) :=
  if bitToBool b then one n else zero n

@[simp] theorem rawInputs_rowSeed {n : Nat} (x : Fin n → Bool) (b : ZMod 2) :
    rawInputs x (rowSeed b) = bitToBool b := by
  cases he : bitToBool b <;> simp [rowSeed, he]

/-- A matrix entry chooses a live input or the public zero, with no NAND gates. -/
def rowTerm {n : Nat} (a : BinaryWord n) (i : Fin n) : Circuit (n + 2) 1 :=
  Circuit.select (fun _ => if bitToBool (a i) then i.castAdd 2 else zero n)

@[simp] theorem rowTerm_eval {n : Nat} (a u : BinaryWord n) (i : Fin n) :
    (rowTerm a i).eval (rawInputs (fun k => bitToBool (u k))) 0 =
      bitToBool (a i * u i) := by
  have aux (z : ZMod 2) : z = 0 ∨ z = 1 := by fin_cases z <;> simp
  have hb := aux (a i)
  rcases hb with hb | hb <;> simp [rowTerm, hb]

@[simp] theorem rowTerm_gates {n : Nat} (a : BinaryWord n) (i : Fin n) :
    (rowTerm a i).gates = 0 := rfl

/-- A row test accepts exactly when its affine parity is zero. -/
def rowZeroCircuit {n : Nat} (a : BinaryWord n) (b : ZMod 2) : Circuit (n + 2) 1 :=
  (parityCircuit (rowSeed b) (rowTerm a)).comp Circuit.not

@[simp] theorem rowZeroCircuit_eval {n : Nat} (a u : BinaryWord n) (b : ZMod 2) :
    (rowZeroCircuit a b).eval (rawInputs (fun i => bitToBool (u i))) 0 =
      decide ((∑ i, a i * u i) + b = 0) := by
  simp only [rowZeroCircuit, Circuit.eval_comp, Circuit.eval_not]
  rw [parityCircuit_eval (rowSeed b) (rowTerm a) _ b (fun i => a i * u i)
    (rawInputs_rowSeed _ b) (fun i => rowTerm_eval a u i), add_comm b]
  generalize (∑ i, a i * u i) + b = z
  fin_cases z <;> decide

@[simp] theorem rowZeroCircuit_gates {n : Nat} (a : BinaryWord n) (b : ZMod 2) :
    (rowZeroCircuit a b).gates = 4 * n + 1 := by simp [rowZeroCircuit]

/-- Compile the selected prefix of the full affine tape by polynomial row parity. -/
def hashCircuit {n : Nat} (h : IsolationOutcome n) : Circuit (n + 2) 1 :=
  Circuit.all (one n) (fun r : Fin (isolationMenuIndex h.1) =>
    rowZeroCircuit (h.2.1 (Fin.castLE (isolationMenuIndex_le h.1) r))
      (h.2.2 (Fin.castLE (isolationMenuIndex_le h.1) r)))

@[simp] theorem hashCircuit_eval {n : Nat} (h : IsolationOutcome n) (u : BinaryWord n) :
    (hashCircuit h).eval (rawInputs (fun i => bitToBool (u i))) 0 =
      decide (affineHashPrefix (isolationMenuIndex h.1) (isolationMenuIndex_le h.1)
        h.2 u = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hashCircuit, Circuit.eval_all _ _ _ (rawInputs_one _), rowZeroCircuit_eval,
    decide_eq_true_eq]
  constructor
  · intro hr
    funext r
    exact hr r
  · intro he r
    exact congrFun he r

/-- The exact chosen-prefix NAND cost, including all row tests and conjunctions. -/
theorem hashCircuit_gates {n : Nat} (h : IsolationOutcome n) :
    (hashCircuit h).gates = isolationMenuIndex h.1 * (4 * n + 3) := by
  simp [hashCircuit]
  ring

/-- Full-tape public polynomial upper bound, independent of the chosen index. -/
theorem hashCircuit_gates_le {n : Nat} (h : IsolationOutcome n) :
    (hashCircuit h).gates ≤ isolationMenuLength n * (4 * n + 3) := by
  rw [hashCircuit_gates]
  exact Nat.mul_le_mul_right (4 * n + 3) (isolationMenuIndex_le h.1)

/-- The isolation menu is linear in the original word length, giving a quadratic bound. -/
theorem hashCircuit_gates_le_quadratic {n : Nat} (h : IsolationOutcome n) :
    (hashCircuit h).gates ≤ 2 * (n + 1) * (4 * n + 3) := by
  have hm : isolationMenuLength n ≤ 2 * (n + 1) := by
    exact (pow_clog_lt_twice (n + 1) (by omega)).le
  exact (hashCircuit_gates_le h).trans (Nat.mul_le_mul_right (4 * n + 3) hm)

end NuSeal.SourcePaddingCircuit
