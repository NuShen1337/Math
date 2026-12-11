import Theoretical.Circuits.NandBitVector

/-! # Compositional Boolean tests for the source NAND circuit -/
namespace NuSeal.NandArithmetic
open scoped BigOperators

/-- A fixed conjunction of independently constructed tests. -/
def Circuit.all {n : Nat} (one : Fin n) : {k : Nat} → (Fin k → Circuit n 1) → Circuit n 1
  | 0, _ => select (fun _ => one)
  | k + 1, cs => ((all one (fun i => cs i.castSucc)).fanout (cs (Fin.last k))).comp and

@[simp] theorem Circuit.eval_all {n k : Nat} (one : Fin n) (cs : Fin k → Circuit n 1)
    (x : Fin n → Bool) (hx : x one = true) :
    (all one cs).eval x 0 = true ↔ ∀ i, (cs i).eval x 0 = true := by
  induction k with
  | zero => simp [all, hx]
  | succ k ih =>
    simp only [all, eval_comp, eval_and, eval_fanout, Bool.and_eq_true]
    change ((all one (fun i => cs i.castSucc)).eval x 0 = true ∧
      (cs (Fin.last k)).eval x 0 = true) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h, hl⟩ i
      exact Fin.lastCases hl h i
    · intro h
      exact ⟨fun i => h i.castSucc, h (Fin.last k)⟩

@[simp] theorem Circuit.gates_all {n k : Nat} (one : Fin n) (cs : Fin k → Circuit n 1) :
    (all one cs).gates = (∑ i, (cs i).gates) + 2 * k := by
  induction k with
  | zero => simp [all]
  | succ k ih => simp [all, ih, Fin.sum_univ_castSucc]; omega

/-- Unsigned comparison of two bundles, with the public one wire. -/
def Circuit.checkLE {n w : Nat} (one : Fin n) (a b : Circuit n w) : Circuit n 1 :=
  (a.fanout (b.fanout (select (fun _ : Fin 1 => one)))).comp (compareLE w)

theorem Circuit.eval_checkLE {n w : Nat} (one : Fin n) (a b : Circuit n w)
    (x : Fin n → Bool) (hx : x one = true) :
    (checkLE one a b).eval x 0 = true ↔ wordValue (a.eval x) ≤ wordValue (b.eval x) := by
  simp only [checkLE, eval_comp, eval_fanout, eval_select, Function.comp_def, hx]
  exact eval_compareLE w (a.eval x) (b.eval x)

@[simp] theorem Circuit.gates_checkLE {n w : Nat} (one : Fin n) (a b : Circuit n w) :
    (checkLE one a b).gates = a.gates + b.gates + 20 * w := by
  simp [checkLE]

/-- Equality is two linear unsigned comparisons and one conjunction. -/
def Circuit.checkEQ {n w : Nat} (one : Fin n) (a b : Circuit n w) : Circuit n 1 :=
  ((checkLE one a b).fanout (checkLE one b a)).comp and

theorem Circuit.eval_checkEQ {n w : Nat} (one : Fin n) (a b : Circuit n w)
    (x : Fin n → Bool) (hx : x one = true) :
    (checkEQ one a b).eval x 0 = true ↔ wordValue (a.eval x) = wordValue (b.eval x) := by
  simp only [checkEQ, eval_comp, eval_and, eval_fanout]
  change ((checkLE one a b).eval x 0 && (checkLE one b a).eval x 0) = true ↔ _
  rw [Bool.and_eq_true, eval_checkLE one a b x hx, eval_checkLE one b a x hx]
  exact le_antisymm_iff.symm

@[simp] theorem Circuit.gates_checkEQ {n w : Nat} (one : Fin n) (a b : Circuit n w) :
    (checkEQ one a b).gates = 2 * (a.gates + b.gates) + 40 * w + 2 := by
  simp [checkEQ]
  omega

/-- Gate each bit by a single shared selector output. -/
def Circuit.mask {n w : Nat} (a : Circuit n w) (s : Circuit n 1) : Circuit n w :=
  (a.fanout s).comp (bundle fun i => and.relabel
    (fun j => if j = 0 then i.castAdd 1 else (0 : Fin 1).natAdd w))

@[simp] theorem Circuit.eval_mask {n w : Nat} (a : Circuit n w) (s : Circuit n 1)
    (x : Fin n → Bool) : (mask a s).eval x = fun i => a.eval x i && s.eval x 0 := by
  funext i
  simp [mask, Fin.append, Function.comp_def]

@[simp] theorem Circuit.gates_mask {n w : Nat} (a : Circuit n w) (s : Circuit n 1) :
    (mask a s).gates = a.gates + s.gates + 2 * w := by
  simp [mask]
  omega

@[simp] theorem wordValue_false (w : Nat) : wordValue (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [wordValue, bitValue, ih]

theorem Circuit.mask_value {n w : Nat} (a : Circuit n w) (s : Circuit n 1)
    (x : Fin n → Bool) : wordValue ((mask a s).eval x) =
      if s.eval x 0 then wordValue (a.eval x) else 0 := by
  rw [eval_mask]
  cases h : s.eval x 0 <;> simp []

/-- Every finite sum of bounded words fits in an explicitly linear larger width. -/
theorem sum_lt_pow_width {k b w : Nat} (v : Fin k → Nat)
    (hv : ∀ i, v i < 2 ^ b) (hw : b + k ≤ w) : ∑ i, v i < 2 ^ w := by
  have hsum : ∑ i, v i ≤ k * 2 ^ b := by
    calc
      ∑ i, v i ≤ ∑ _i : Fin k, 2 ^ b := Finset.sum_le_sum (fun i _ => (hv i).le)
      _ = k * 2 ^ b := by simp
  calc
    ∑ i, v i ≤ k * 2 ^ b := hsum
    _ < 2 ^ k * 2 ^ b := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := k)) (by positivity)
    _ = 2 ^ (b + k) := by rw [pow_add]; ac_rfl
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw

theorem Circuit.eval_andPair {n : Nat} (a b : Circuit n 1) (x : Fin n → Bool) :
    ((a.fanout b).comp and).eval x 0 = (a.eval x 0 && b.eval x 0) := by
  simp [Fin.append, Fin.addCases]

end NuSeal.NandArithmetic
