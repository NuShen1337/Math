import Theoretical.Source.SourceCircuitChecks
import Theoretical.Source.SourceCircuitSums
import Theoretical.Circuits.NandMultiply

/-! # Polynomial NAND long division for the raw KE checker

Binary remainder is a fixed DAG, with one compare/subtract/select stage per
input bit. The modulus is a public constant; the dividend is arbitrary input.
No truth table or correctness certificate is part of the circuit syntax.
-/
namespace NuSeal.NandArithmetic
open scoped BigOperators

/-- Two's-complement subtraction, truncated to the original width. -/
def Circuit.subWords {n w : Nat} (one : Fin n) (a b : Circuit n w) : Circuit n w :=
  (a.fanout ((b.comp (mapNot w)).fanout (select (fun _ : Fin 1 => one)))).comp
    ((adder w).mapOutput Fin.castSucc)

@[simp] theorem Circuit.gates_subWords {n w : Nat} (one : Fin n)
    (a b : Circuit n w) : (subWords one a b).gates = a.gates + b.gates + 20 * w := by
  simp [subWords]
  omega

theorem Circuit.subWords_value {n w : Nat} (one : Fin n) (a b : Circuit n w)
    (x : Fin n → Bool) (hone : x one = true)
    (hle : wordValue (b.eval x) ≤ wordValue (a.eval x)) :
    wordValue ((subWords one a b).eval x) = wordValue (a.eval x) - wordValue (b.eval x) := by
  simp only [subWords, eval_comp, eval_fanout, eval_mapOutput, eval_mapNot, eval_select]
  change wordValue (fun i => (adder w).eval
    (adderInputs (a.eval x) (fun i => !(b.eval x i)) (x one)) i.castSucc) = _
  rw [hone, wordValue_dropLast_mod, adder_value]
  have hc := wordValue_complement (b.eval x)
  have ha := wordValue_lt (a.eval x)
  have hp : 0 < 2 ^ w := by positivity
  have he : wordValue (a.eval x) + wordValue (fun i => !(b.eval x i)) + bitValue true =
      (wordValue (a.eval x) - wordValue (b.eval x)) + 2 ^ w := by
    change wordValue (a.eval x) + wordValue (fun i => !(b.eval x i)) + 1 = _
    omega
  rw [he, Nat.add_mod]
  simp only [Nat.mod_self, Nat.add_zero, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by omega)

/-- Select between bundles after computing each branch and selector once. -/
def Circuit.muxWords {n w : Nat} (s : Circuit n 1) (a b : Circuit n w) : Circuit n w :=
  (s.fanout (a.fanout b)).comp (bundle fun i => mux.relabel
    (fun j => if j = 0 then (0 : Fin 1).castAdd (w+w)
      else if j = 1 then (i.castAdd w).natAdd 1 else (i.natAdd w).natAdd 1))

@[simp] theorem Circuit.gates_muxWords {n w : Nat} (s : Circuit n 1)
    (a b : Circuit n w) : (muxWords s a b).gates = s.gates + a.gates + b.gates + 8*w := by
  simp [muxWords]
  omega

@[simp] theorem Circuit.eval_muxWords {n w : Nat} (s : Circuit n 1)
    (a b : Circuit n w) (x : Fin n → Bool) :
    (muxWords s a b).eval x = if s.eval x 0 then a.eval x else b.eval x := by
  funext i
  simp only [muxWords, eval_comp, eval_bundle, eval_relabel, eval_mux, eval_fanout,
    Function.comp_apply]
  simp [Fin.append]
  cases s.eval x 0 <;> simp [Fin.addCases, Fin.natAdd]

/-- Prepend a bit and discard the old highest bit. -/
def Circuit.shiftWord {n w : Nat} (a : Circuit n w) (bit : Fin n) : Circuit n w :=
  (a.shiftOutput bit).mapOutput Fin.castSucc

@[simp] theorem Circuit.gates_shiftWord {n w : Nat} (a : Circuit n w) (bit : Fin n) :
    (shiftWord a bit).gates = a.gates := by simp [shiftWord]

theorem Circuit.shiftWord_value {n w : Nat} (a : Circuit n w) (bit : Fin n)
    (x : Fin n → Bool) : wordValue ((shiftWord a bit).eval x) =
      (bitValue (x bit) + 2 * wordValue (a.eval x)) % 2 ^ w := by
  simp only [shiftWord, eval_mapOutput, eval_shiftOutput, Function.comp_def]
  rw [wordValue_dropLast_mod]
  rfl

/-- Stage inputs: a (w+1)-bit remainder, next dividend bit, pinned one. -/
def remInputs {w : Nat} (r : Fin (w+1) → Bool) (b : Bool) : Fin ((w+1)+2) → Bool :=
  Fin.append r ![b, true]
def remOne (w : Nat) : Fin ((w+1)+2) := (1 : Fin 2).natAdd (w+1)
def remBit (w : Nat) : Fin ((w+1)+2) := (0 : Fin 2).natAdd (w+1)
def remWord (w : Nat) : Circuit ((w+1)+2) (w+1) := Circuit.select (fun i => i.castAdd 2)

@[simp] theorem remInputs_one {w : Nat} (r : Fin (w+1) → Bool) (b : Bool) :
    remInputs r b (remOne w) = true := by simp [remInputs, remOne]
@[simp] theorem remInputs_bit {w : Nat} (r : Fin (w+1) → Bool) (b : Bool) :
    remInputs r b (remBit w) = b := by simp [remInputs, remBit]
@[simp] theorem remWord_eval {w : Nat} (r : Fin (w+1) → Bool) (b : Bool) :
    (remWord w).eval (remInputs r b) = r := by funext i; simp [remWord, remInputs]

/-- One reduction of a doubled remainder. Width and topology depend only on w,q. -/
def Circuit.remainderStep (w q : Nat) : Circuit ((w+1)+2) (w+1) :=
  let o := remOne w
  let t := (remWord w).shiftWord (remBit w)
  let c := constWord o (w+1) q
  muxWords (checkLE o c t) (subWords o t c) t

@[simp] theorem Circuit.gates_remainderStep (w q : Nat) :
    (remainderStep w q).gates = 48 * (w+1) + 2 := by
  simp [remainderStep, remWord]
  omega

theorem Circuit.remainderStep_value (w q : Nat) (hq : 0 < q) (hqfit : q ≤ 2 ^ w)
    (r : Fin (w+1) → Bool) (b : Bool) (hr : wordValue r < q) :
    wordValue ((remainderStep w q).eval (remInputs r b)) =
      (bitValue b + 2 * wordValue r) % q := by
  let t := (remWord w).shiftWord (remBit w)
  let c := constWord (remOne w) (w+1) q
  have hb : bitValue b ≤ 1 := by cases b <;> decide
  have hp : 2 ^ (w+1) = 2 * 2 ^ w := by rw [pow_succ]; omega
  have htf : bitValue b + 2 * wordValue r < 2 ^ (w+1) := by omega
  have ht : wordValue (t.eval (remInputs r b)) = bitValue b + 2 * wordValue r := by
    rw [shiftWord_value]
    simp only [remInputs_bit, remWord_eval]
    exact Nat.mod_eq_of_lt htf
  have hc : wordValue (c.eval (remInputs r b)) = q :=
    constWord_value _ _ _ _ (remInputs_one r b) (by omega)
  have hs := eval_checkLE (remOne w) c t (remInputs r b) (remInputs_one r b)
  rw [hc, ht] at hs
  change wordValue ((muxWords (checkLE (remOne w) c t)
    (subWords (remOne w) t c) t).eval (remInputs r b)) = _
  rw [eval_muxWords]
  by_cases hle : q ≤ bitValue b + 2 * wordValue r
  · rw [ite_eq_left (hs.mpr hle), subWords_value _ _ _ _ (remInputs_one r b) (by rw [hc, ht]; exact hle), ht, hc]
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
  · have hfalse : (checkLE (remOne w) c t).eval (remInputs r b) 0 = false :=
      Bool.eq_false_iff.mpr (fun h => hle (hs.mp h))
    simp only [hfalse, Bool.false_eq_true, ite_false]
    rw [ht, Nat.mod_eq_of_lt (by omega)]

/-- Dividend bits followed by one shared true input. -/
def divInputs {n : Nat} (a : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.lastCases true a

@[simp] theorem divInputs_raw {n : Nat} (a : Fin n → Bool) (i : Fin n) :
    divInputs a i.castSucc = a i := by simp [divInputs]
@[simp] theorem divInputs_one {n : Nat} (a : Fin n → Bool) :
    divInputs a (Fin.last n) = true := by simp [divInputs]

theorem divInputs_tail {n : Nat} (a : Fin (n+1) → Bool) :
    divInputs a ∘ Fin.succ = divInputs (fun i => a i.succ) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [divInputs]
  · change divInputs a j.succ.castSucc = _
    simp only [divInputs, Fin.lastCases_castSucc]

/-- High-to-low binary long division, sharing every computed remainder. -/
def Circuit.remainder (w q : Nat) : (n : Nat) → Circuit (n+1) (w+1)
  | 0 => constWord 0 (w+1) 0
  | n+1 =>
    (((remainder w q n).relabel Fin.succ).fanout
      (select (fun i : Fin 2 => if i = 0 then 0 else Fin.last (n+1)))).comp
        (remainderStep w q)

@[simp] theorem Circuit.gates_remainder (w q n : Nat) :
    (remainder w q n).gates = 1 + n * (48 * (w+1) + 2) := by
  induction n with
  | zero => simp [remainder]
  | succ n ih => simp [remainder, ih]; ring

/-- Correct for every dividend word, with no honest-input or canonicality premise. -/
theorem Circuit.remainder_value (w q n : Nat) (hq : 0 < q) (hqfit : q ≤ 2 ^ w)
    (a : Fin n → Bool) :
    wordValue ((remainder w q n).eval (divInputs a)) = wordValue a % q := by
  induction n with
  | zero =>
    have hone : divInputs a (0 : Fin 1) = true := by
      have he : (0 : Fin 1) = Fin.last 0 := Subsingleton.elim _ _
      rw [he]
      exact divInputs_one a
    rw [remainder, constWord_value _ _ _ _ hone (by positivity)]
    simp [wordValue]
  | succ n ih =>
    let tail := (remainder w q n).eval (divInputs (fun i => a i.succ))
    have ht : wordValue tail = wordValue (fun i => a i.succ) % q := ih _
    have hin : Fin.append tail
        (divInputs a ∘ fun i : Fin 2 => if i = 0 then 0 else Fin.last (n+1)) =
        remInputs tail (a 0) := by
      unfold remInputs
      apply congrArg (Fin.append tail)
      funext i
      fin_cases i
      · change divInputs a ((0 : Fin (n+1)).castSucc) = a 0
        exact divInputs_raw _ _
      · change divInputs a (Fin.last (n+1)) = true
        exact divInputs_one _
    simp only [remainder, eval_comp, eval_fanout, eval_relabel, eval_select, divInputs_tail]
    change wordValue ((remainderStep w q).eval (Fin.append tail _)) = _
    rw [hin, remainderStep_value w q hq hqfit tail (a 0) (by rw [ht]; exact Nat.mod_lt _ hq), ht]
    change (bitValue (a 0) + 2 * (wordValue (fun i => a i.succ) % q)) % q =
      (bitValue (a 0) + 2 * wordValue (fun i => a i.succ)) % q
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

/-- Apply long division to any word-valued subcircuit, appended exactly once. -/
def Circuit.modWord {n b : Nat} (one : Fin n) (a : Circuit n b) (w q : Nat) :
    Circuit n (w+1) :=
  (a.fanout (select (fun _ : Fin 1 => one))).comp (remainder w q b)

@[simp] theorem Circuit.gates_modWord {n b : Nat} (one : Fin n)
    (a : Circuit n b) (w q : Nat) :
    (modWord one a w q).gates = a.gates + 1 + b * (48*(w+1)+2) := by
  simp [modWord]
  omega

theorem Circuit.modWord_value {n b : Nat} (one : Fin n) (a : Circuit n b)
    (w q : Nat) (x : Fin n → Bool) (hone : x one = true)
    (hq : 0 < q) (hqfit : q ≤ 2 ^ w) :
    wordValue ((modWord one a w q).eval x) = wordValue (a.eval x) % q := by
  simp only [modWord, eval_comp, eval_fanout, eval_select]
  have hin : Fin.append (a.eval x) (x ∘ fun _ : Fin 1 => one) = divInputs (a.eval x) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hl : Fin.last b = (0 : Fin 1).natAdd b := by apply Fin.ext; simp
      rw [hl, Fin.append_right]
      simp [hone, divInputs, ← hl]
    · change Fin.append _ _ (j.castAdd 1) = _
      simp [divInputs]
  rw [hin, remainder_value w q b hq hqfit]

end NuSeal.NandArithmetic
