import Theoretical.Circuits.NandBitVector

/-!
# Fixed-width constants and sums as explicit NAND DAGs

The one input is a shared, externally pinned true wire.  Every summand circuit
is appended exactly once; the accumulated word is passed directly to the next
ripple adder.  Correctness and gate counts are proved separately from syntax.
-/
namespace NuSeal.NandArithmetic
open Compiler

/-- Little-endian, fixed-width binary representation of a natural number. -/
def natWord : (w v : Nat) → Fin w → Bool
  | 0, _ => Fin.elim0
  | w + 1, v => Fin.cases (decide (v % 2 = 1)) (natWord w (v / 2))

theorem bitValue_natWord_head (v : Nat) :
    bitValue (decide (v % 2 = 1)) = v % 2 := by
  have h := Nat.mod_lt v (by omega : 0 < 2)
  by_cases hv : v % 2 = 1
  · simp [hv, bitValue]
  · have hz : v % 2 = 0 := by omega
    simp [hz, bitValue]

theorem wordValue_natWord (w v : Nat) (hv : v < 2 ^ w) :
    wordValue (natWord w v) = v := by
  induction w generalizing v with
  | zero => simp [wordValue] at *; omega
  | succ w ih =>
    have hdiv : v / 2 < 2 ^ w := by
      rw [pow_succ] at hv
      omega
    change bitValue (decide (v % 2 = 1)) + 2 * wordValue (natWord w (v / 2)) = v
    rw [bitValue_natWord_head, ih (v / 2) hdiv]
    omega

/-- One shared NAND generates zero; every constant bit is only a wire selection. -/
def Circuit.constWord {n : Nat} (one : Fin n) (w v : Nat) : Circuit n w :=
  ((select id).fanout (not.relabel (fun _ => one))).mapOutput
    (fun i => if natWord w v i then one.castAdd 1 else (0 : Fin 1).natAdd n)

@[simp] theorem Circuit.gates_constWord {n : Nat} (one : Fin n) (w v : Nat) :
    (constWord one w v).gates = 1 := by simp [constWord]

@[simp] theorem Circuit.eval_constWord {n : Nat} (one : Fin n) (w v : Nat)
    (x : Fin n → Bool) (h : x one = true) :
    (constWord one w v).eval x = natWord w v := by
  funext i
  simp only [constWord, eval_mapOutput, eval_fanout, eval_select, eval_relabel,
    Function.comp_apply]
  cases hb : natWord w v i <;> simp [h, Fin.append]

 theorem Circuit.constWord_value {n : Nat} (one : Fin n) (w v : Nat)
    (x : Fin n → Bool) (hone : x one = true) (hv : v < 2 ^ w) :
    wordValue ((constWord one w v).eval x) = v := by
  rw [eval_constWord one w v x hone, wordValue_natWord w v hv]

/-- Discarding a word's high bit computes its value modulo the lower width. -/
theorem wordValue_dropLast_mod {w : Nat} (x : Fin (w + 1) → Bool) :
    wordValue (fun i => x i.castSucc) = wordValue x % 2 ^ w := by
  rw [wordValue_last x, Nat.add_mod]
  simp [Nat.mod_eq_of_lt (wordValue_lt (fun i : Fin w => x i.castSucc))]

/-- Fixed-width addition, with an explicit zero carry and discarded high bit. -/
def Circuit.addWords {n w : Nat} (one : Fin n) (a b : Circuit n w) : Circuit n w :=
  (a.fanout (b.fanout (not.relabel (fun _ => one)))).comp
    ((adder w).mapOutput Fin.castSucc)

@[simp] theorem Circuit.gates_addWords {n w : Nat} (one : Fin n)
    (a b : Circuit n w) :
    (addWords one a b).gates = a.gates + b.gates + 1 + 19 * w := by
  simp [addWords]
  omega

theorem Circuit.addWords_value_mod {n w : Nat} (one : Fin n)
    (a b : Circuit n w) (x : Fin n → Bool) (hone : x one = true) :
    wordValue ((addWords one a b).eval x) =
      (wordValue (a.eval x) + wordValue (b.eval x)) % 2 ^ w := by
  have hz : not.eval (x ∘ fun _ : Fin 1 => one) = fun _ => false := by
    funext i
    simp [hone]
  simp only [addWords, eval_comp, eval_mapOutput, eval_fanout, eval_relabel, hz]
  change wordValue (fun i => (adder w).eval
    (adderInputs (a.eval x) (b.eval x) false) i.castSucc) = _
  rw [wordValue_dropLast_mod, adder_value]
  simp [bitValue]

theorem Circuit.addWords_value {n w : Nat} (one : Fin n)
    (a b : Circuit n w) (x : Fin n → Bool) (hone : x one = true)
    (hbound : wordValue (a.eval x) + wordValue (b.eval x) < 2 ^ w) :
    wordValue ((addWords one a b).eval x) =
      wordValue (a.eval x) + wordValue (b.eval x) := by
  rw [addWords_value_mod one a b x hone, Nat.mod_eq_of_lt hbound]

/-- A serial sum of word-valued DAGs, with no duplicated prefix circuit. -/
def Circuit.sumWords {n w : Nat} (one : Fin n) :
    {k : Nat} → (Fin k → Circuit n w) → Circuit n w
  | 0, _ => constWord one w 0
  | k + 1, cs => addWords one (sumWords one (fun i => cs i.castSucc)) (cs (Fin.last k))

@[simp] theorem Circuit.gates_sumWords {n w k : Nat} (one : Fin n)
    (cs : Fin k → Circuit n w) :
    (sumWords one cs).gates = (∑ i, (cs i).gates) + 1 + k * (1 + 19 * w) := by
  induction k with
  | zero => simp [sumWords]
  | succ k ih =>
    simp only [sumWords, gates_addWords, ih, Fin.sum_univ_castSucc]
    ring

/-- If the full natural-number sum fits, every intermediate addition fits. -/
theorem Circuit.sumWords_value {n w k : Nat} (one : Fin n)
    (cs : Fin k → Circuit n w) (x : Fin n → Bool) (hone : x one = true)
    (hbound : (∑ i, wordValue ((cs i).eval x)) < 2 ^ w) :
    wordValue ((sumWords one cs).eval x) = ∑ i, wordValue ((cs i).eval x) := by
  induction k with
  | zero =>
    simp only [sumWords, Finset.univ_eq_empty, Finset.sum_empty]
    exact constWord_value one w 0 x hone (by positivity)
  | succ k ih =>
    rw [Fin.sum_univ_castSucc] at hbound ⊢
    have hp : (∑ i : Fin k, wordValue ((cs i.castSucc).eval x)) < 2 ^ w := by omega
    have hv := ih (fun i => cs i.castSucc) hp
    simp only [sumWords]
    rw [addWords_value one _ _ x hone (by rw [hv]; exact hbound), hv]

/-- Uniform per-summand bounds yield a linear-size accumulator. -/
theorem Circuit.gates_sumWords_le {n w k : Nat} (one : Fin n)
    (cs : Fin k → Circuit n w) (cost : Nat) (hcost : ∀ i, (cs i).gates ≤ cost) :
    (sumWords one cs).gates ≤ k * (cost + 1 + 19 * w) + 1 := by
  rw [gates_sumWords]
  have hs : (∑ i, (cs i).gates) ≤ k * cost := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcost i)
  nlinarith

/-- Changing a width by an equality does not change numerical interpretation. -/
theorem wordValue_cast {a b : Nat} (h : a = b) (x : Fin b → Bool) :
    wordValue (x ∘ Fin.cast h) = wordValue x := by
  subst b
  rfl

/-- Appending high bits has the usual positional numerical interpretation. -/
theorem source_wordValue_append {a b : Nat} (x : Fin a → Bool) (y : Fin b → Bool) :
    wordValue (Fin.append x y) = wordValue x + 2 ^ a * wordValue y := by
  induction a with
  | zero =>
    rw [Fin.append_left_nil x y rfl, wordValue_cast]
    simp [wordValue]
  | succ a ih =>
    have heq := Fin.append_cons (x 0) (Fin.tail x) y
    rw [Fin.cons_self_tail] at heq
    rw [heq, wordValue_cast]
    change bitValue (x 0) + 2 * wordValue (Fin.append (Fin.tail x) y) = _
    rw [ih]
    change bitValue (x 0) + 2 * (wordValue (fun i => x i.succ) + 2 ^ a * wordValue y) =
      (bitValue (x 0) + 2 * wordValue (fun i => x i.succ)) + 2 ^ (a + 1) * wordValue y
    rw [pow_succ]
    ring

@[simp] theorem sum_wordValue_false (w : Nat) : wordValue (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [wordValue, bitValue, ih]

/-- Append high zero bits, sharing one inverter for every new bit. -/
def Circuit.extendBy {n w : Nat} (one : Fin n) (a : Circuit n w) (d : Nat) :
    Circuit n (w + d) :=
  (a.fanout (not.relabel (fun _ => one))).mapOutput
    (Fin.addCases (fun i => i.castAdd 1) (fun _ => (0 : Fin 1).natAdd w))

@[simp] theorem Circuit.gates_extendBy {n w : Nat} (one : Fin n)
    (a : Circuit n w) (d : Nat) : (extendBy one a d).gates = a.gates + 1 := by
  simp [extendBy]

@[simp] theorem Circuit.eval_extendBy {n w : Nat} (one : Fin n)
    (a : Circuit n w) (d : Nat) (x : Fin n → Bool) (hone : x one = true) :
    (extendBy one a d).eval x = Fin.append (a.eval x) (fun _ => false) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [extendBy, Fin.append, Function.comp_def, hone]

theorem Circuit.extendBy_value {n w : Nat} (one : Fin n)
    (a : Circuit n w) (d : Nat) (x : Fin n → Bool) (hone : x one = true) :
    wordValue ((extendBy one a d).eval x) = wordValue (a.eval x) := by
  rw [eval_extendBy one a d x hone, source_wordValue_append]
  simp

/-- Cast only an output width; this does not add NAND gates. -/
def Circuit.castWidth {n a b : Nat} (h : a = b) (c : Circuit n a) : Circuit n b :=
  c.mapOutput (Fin.cast h.symm)

@[simp] theorem Circuit.gates_castWidth {n a b : Nat} (h : a = b) (c : Circuit n a) :
    (castWidth h c).gates = c.gates := by simp [castWidth]

theorem Circuit.castWidth_value {n a b : Nat} (h : a = b) (c : Circuit n a)
    (x : Fin n → Bool) : wordValue ((castWidth h c).eval x) = wordValue (c.eval x) := by
  subst b
  rfl

/-- Zero extension to an arbitrary larger output width. -/
def Circuit.zeroExtend {n b : Nat} (one : Fin n) (a : Circuit n b)
    (w : Nat) (hb : b ≤ w) : Circuit n w :=
  castWidth (Nat.add_sub_of_le hb) (extendBy one a (w - b))

@[simp] theorem Circuit.gates_zeroExtend {n b : Nat} (one : Fin n)
    (a : Circuit n b) (w : Nat) (hb : b ≤ w) :
    (zeroExtend one a w hb).gates = a.gates + 1 := by simp [zeroExtend]

theorem Circuit.zeroExtend_value {n b : Nat} (one : Fin n)
    (a : Circuit n b) (w : Nat) (hb : b ≤ w) (x : Fin n → Bool) (hone : x one = true) :
    wordValue ((zeroExtend one a w hb).eval x) = wordValue (a.eval x) := by
  rw [zeroExtend, castWidth_value, extendBy_value one a (w - b) x hone]

end NuSeal.NandArithmetic
