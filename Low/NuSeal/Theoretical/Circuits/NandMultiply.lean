import Theoretical.Circuits.NandBitVector

/-! # Schoolbook multiplication with polynomial NAND cost and exact natural semantics -/
namespace NuSeal.NandArithmetic
open Compiler

theorem wordValue_zero (n : Nat) : wordValue (fun _ : Fin n => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordValue, bitValue, ih]

theorem wordValue_sum {n : Nat} (a : Fin n → Bool) :
    wordValue a = ∑ i, bitValue (a i) * 2 ^ i.val := by
  induction n with
  | zero => simp [wordValue]
  | succ n ih =>
    rw [wordValue, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ, pow_succ]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem wordValue_append_numeric {m n : Nat} (a : Fin m → Bool) (b : Fin n → Bool) :
    wordValue (Fin.append a b) = wordValue a + 2 ^ m * wordValue b := by
  simp only [wordValue_sum, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Fin.val_castAdd, Fin.val_natAdd, pow_add]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem wordValue_mask {n : Nat} (a : Fin n → Bool) (b : Bool) :
    wordValue (fun i => a i && b) = wordValue a * bitValue b := by
  cases b <;> simp [bitValue, wordValue_zero]

theorem addBits_low_value {n : Nat} (a b : Fin n → Bool)
    (h : wordValue a + wordValue b < 2 ^ n) :
    wordValue (fun i => addBits a b false i.castSucc) = wordValue a + wordValue b := by
  have hv := addBits_value a b false
  have hl := wordValue_last (addBits a b false)
  have hc : addBits a b false (Fin.last n) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have hh := (last_true_iff (addBits a b false)).mp ht
    simp [bitValue] at hv
    omega
  simp [hc, bitValue] at hl hv
  omega

/-- Input order: left word, right word, pinned zero. -/
def mulInputs {m n : Nat} (a : Fin m → Bool) (b : Fin n → Bool) (z : Bool) :
    Fin (m + (n + 1)) → Bool := Fin.append a (Fin.append b (fun _ => z))
def mulLeft {m n : Nat} (i : Fin m) : Fin (m + (n + 1)) := i.castAdd (n + 1)
def mulRight {m n : Nat} (i : Fin n) : Fin (m + (n + 1)) := (i.castAdd 1).natAdd m
def mulZero (m n : Nat) : Fin (m + (n + 1)) := ((0 : Fin 1).natAdd n).natAdd m

@[simp] theorem mulInputs_left {m n : Nat} (a : Fin m → Bool) (b : Fin n → Bool)
    (z : Bool) (i : Fin m) : mulInputs a b z (mulLeft i) = a i := by simp [mulInputs, mulLeft, Fin.append]
@[simp] theorem mulInputs_right {m n : Nat} (a : Fin m → Bool) (b : Fin n → Bool)
    (z : Bool) (i : Fin n) : mulInputs a b z (mulRight i) = b i := by simp [mulInputs, mulRight, Fin.append]
@[simp] theorem mulInputs_zero {m n : Nat} (a : Fin m → Bool) (b : Fin n → Bool)
    (z : Bool) : mulInputs a b z (mulZero m n) = z := by simp [mulInputs, mulZero, Fin.append]

def mulTailMap (m n : Nat) : Fin (m + (n + 1)) → Fin (m + ((n + 1) + 1)) :=
  Fin.addCases mulLeft (Fin.addCases (fun i => mulRight i.succ) (fun _ => mulZero m (n + 1)))

@[simp] theorem mulTailMap_eval (m n : Nat) (a : Fin m → Bool) (b : Fin (n + 1) → Bool) (z : Bool) :
    mulInputs a b z ∘ mulTailMap m n = mulInputs a (fun i => b i.succ) z := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [mulTailMap, mulInputs, mulLeft, Fin.append]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
      simp [mulTailMap, mulInputs, mulRight, mulZero, Fin.append]

/-- The low partial product contains m ANDs and n+1 zero-extension wires. -/
def Circuit.partialProduct (m n : Nat) : Circuit (m + ((n + 1) + 1)) (m + (n + 1)) :=
  bundle (Fin.addCases (fun i => and.relabel (fun j => if j = 0 then mulLeft i else mulRight 0))
    (fun _ : Fin (n + 1) => select (fun _ : Fin 1 => mulZero m (n + 1))))

theorem Circuit.eval_partialProduct (m n : Nat) (a : Fin m → Bool) (b : Fin (n + 1) → Bool) :
    (partialProduct m n).eval (mulInputs a b false) =
      Fin.append (fun i => a i && b 0) (fun _ : Fin (n + 1) => false) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [partialProduct, Fin.append, Function.comp_def]

@[simp] theorem Circuit.gates_partialProduct (m n : Nat) : (partialProduct m n).gates = 2 * m := by
  simp [partialProduct, Fin.sum_univ_add, Nat.mul_comm]

/-- Prepend a zero to an existing circuit's output, without introducing a gate. -/
def Circuit.shiftOutput {i n : Nat} (c : Circuit i n) (z : Fin i) : Circuit i (n + 1) :=
  (c.fanout (select (fun _ : Fin 1 => z))).mapOutput (Fin.cases (Fin.last n) Fin.castSucc)

@[simp] theorem Circuit.gates_shiftOutput {i n : Nat} (c : Circuit i n) (z : Fin i) :
    (c.shiftOutput z).gates = c.gates := by simp [shiftOutput]

theorem Circuit.eval_shiftOutput {i n : Nat} (c : Circuit i n) (z : Fin i)
    (x : Fin i → Bool) : (c.shiftOutput z).eval x = Fin.cases (x z) (c.eval x) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [shiftOutput, eval_mapOutput, Function.comp_apply, Fin.cases_zero, eval_fanout]
    have hl : Fin.last n = (0 : Fin 1).natAdd n := by apply Fin.ext; simp
    rw [hl, Fin.append_right]
    rfl
  · simp only [shiftOutput, eval_mapOutput, Function.comp_apply, Fin.cases_succ, eval_fanout]
    change Fin.append _ _ (k.castAdd 1) = _
    rw [Fin.append_left]

/-- Schoolbook multiplication. The final output width is m+n, fixed beforehand. -/
def Circuit.multiply (m : Nat) : (n : Nat) → Circuit (m + (n + 1)) (m + n)
  | 0 => select (fun _ => mulZero m 0)
  | n + 1 =>
    let previous := (multiply m n).relabel (mulTailMap m n)
    let shifted := previous.shiftOutput (mulZero m (n + 1))
    let zero := select (fun _ : Fin 1 => mulZero m (n + 1))
    ((partialProduct m n).fanout (shifted.fanout zero)).comp
      ((adder (m + (n + 1))).mapOutput Fin.castSucc)

theorem Circuit.multiply_value (m n : Nat) (a : Fin m → Bool) (b : Fin n → Bool) :
    wordValue ((multiply m n).eval (mulInputs a b false)) = wordValue a * wordValue b := by
  induction n with
  | zero =>
    have h : (multiply m 0).eval (mulInputs a b false) = fun _ => false := by
      funext i
      simp [multiply]
    rw [h, wordValue_zero]
    simp [wordValue]
  | succ n ih =>
    simp only [multiply, eval_comp, eval_fanout, eval_mapOutput,
      eval_partialProduct, eval_shiftOutput, eval_relabel, mulTailMap_eval, mulInputs_zero, eval_select]
    have hz : mulInputs a b false ∘ (fun _ : Fin 1 => mulZero m (n + 1)) = fun _ => false := by
      funext i; simp
    rw [hz]
    change wordValue (fun i => (adder (m + (n + 1))).eval
      (adderInputs (Fin.append (fun i => a i && b 0) (fun _ => false))
        (Fin.cases false ((multiply m n).eval (mulInputs a (fun i => b i.succ) false))) false)
      i.castSucc) = _
    rw [eval_adder]
    have hp : wordValue (Fin.append (fun i => a i && b 0) (fun _ : Fin (n + 1) => false)) =
        wordValue a * bitValue (b 0) := by rw [wordValue_append_numeric, wordValue_zero, wordValue_mask]; omega
    have hs : wordValue (Fin.cases false ((multiply m n).eval (mulInputs a (fun i => b i.succ) false))) =
        2 * (wordValue a * wordValue (fun i => b i.succ)) := by
      change bitValue false + 2 * wordValue ((multiply m n).eval (mulInputs a (fun i => b i.succ) false)) = _
      rw [ih]
      simp [bitValue]
    have hsum : wordValue (Fin.append (fun i => a i && b 0) (fun _ : Fin (n + 1) => false)) +
        wordValue (Fin.cases false ((multiply m n).eval (mulInputs a (fun i => b i.succ) false))) =
        wordValue a * wordValue b := by rw [hp, hs]; simp only [wordValue]; ring
    have hbound : wordValue a * wordValue b < 2 ^ (m + (n + 1)) := by
      rw [pow_add]
      exact Nat.mul_lt_mul'' (wordValue_lt a) (wordValue_lt b)
    apply (addBits_low_value _ _ ?_).trans
    · exact hsum
    · exact hsum.trans_lt hbound

theorem Circuit.gates_multiply (m n : Nat) : (multiply m n).gates ≤ 21 * n * (m + n + 1) := by
  induction n with
  | zero => simp [multiply]
  | succ n ih =>
    simp only [multiply, gates_comp, gates_fanout, gates_partialProduct, gates_shiftOutput,
      gates_relabel, gates_select, gates_mapOutput, gates_adder]
    nlinarith

end NuSeal.NandArithmetic
