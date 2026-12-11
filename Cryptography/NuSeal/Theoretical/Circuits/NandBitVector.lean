import Theoretical.Circuits.NandArithmetic

/-! # Linear ripple-carry arithmetic over explicit shared NAND DAGs -/
namespace NuSeal.NandArithmetic
open Compiler

/-- Little-endian numerical interpretation, with no quotient or overflow. -/
def wordValue : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, x => bitValue (x 0) + 2 * wordValue (fun i => x i.succ)

theorem wordValue_lt {n : Nat} (x : Fin n → Bool) : wordValue x < 2 ^ n := by
  induction n with
  | zero => simp [wordValue]
  | succ n ih =>
    have h := ih (fun i => x i.succ)
    simp only [wordValue, pow_succ]
    cases x 0 <;> simp [bitValue] <;> omega

def adderInputs {n : Nat} (a b : Fin n → Bool) (carry : Bool) :
    Fin (n + (n + 1)) → Bool := Fin.append a (Fin.append b (fun _ => carry))

def leftSlot {n : Nat} (i : Fin n) : Fin (n + (n + 1)) := i.castAdd (n + 1)
def rightSlot {n : Nat} (i : Fin n) : Fin (n + (n + 1)) := (i.castAdd 1).natAdd n
def carrySlot (n : Nat) : Fin (n + (n + 1)) := ((0 : Fin 1).natAdd n).natAdd n

@[simp] theorem adderInputs_left {n : Nat} (a b : Fin n → Bool) (c : Bool) (i : Fin n) :
    adderInputs a b c (leftSlot i) = a i := by simp [adderInputs, leftSlot, Fin.append]
@[simp] theorem adderInputs_right {n : Nat} (a b : Fin n → Bool) (c : Bool) (i : Fin n) :
    adderInputs a b c (rightSlot i) = b i := by simp [adderInputs, rightSlot, Fin.append]
@[simp] theorem adderInputs_carry {n : Nat} (a b : Fin n → Bool) (c : Bool) :
    adderInputs a b c (carrySlot n) = c := by simp [adderInputs, carrySlot, Fin.append]

def addBits : {n : Nat} → (Fin n → Bool) → (Fin n → Bool) → Bool → (Fin (n + 1) → Bool)
  | 0, _, _, c => fun _ => c
  | _ + 1, a, b, c => Fin.cases (a 0 ^^ b 0 ^^ c)
      (addBits (fun i => a i.succ) (fun i => b i.succ)
        ((a 0 && b 0) || ((a 0 ^^ b 0) && c)))

theorem addBits_value {n : Nat} (a b : Fin n → Bool) (c : Bool) :
    wordValue (addBits a b c) = wordValue a + wordValue b + bitValue c := by
  induction n generalizing c with
  | zero => simp [addBits, wordValue]
  | succ n ih =>
    change bitValue (a 0 ^^ b 0 ^^ c) + 2 *
      wordValue (addBits (fun i => a i.succ) (fun i => b i.succ)
        ((a 0 && b 0) || ((a 0 ^^ b 0) && c))) = _
    rw [ih]
    simp only [wordValue]
    have h := fullAdder_value (a 0) (b 0) c
    omega

/-- The initial low-bit gate and all untouched input wires. -/
def adderLow (n : Nat) : Circuit ((n + 1) + ((n + 1) + 1)) 2 :=
  Circuit.fullAdder.relabel (fun i => if i = 0 then leftSlot 0
    else if i = 1 then rightSlot 0 else carrySlot (n + 1))

theorem adderLow_eval (n : Nat) (a b : Fin (n + 1) → Bool) (c : Bool) :
    (adderLow n).eval (adderInputs a b c) =
      Fin.cases (a 0 ^^ b 0 ^^ c) (fun _ => (a 0 && b 0) || ((a 0 ^^ b 0) && c)) := by
  simp [adderLow, Circuit.eval_fullAdder, Function.comp_def]

def adderTailMap (n : Nat) :
    Fin (n + (n + 1)) → Fin (((n + 1) + ((n + 1) + 1)) + 2) :=
  Fin.addCases (fun i => (leftSlot i.succ).castAdd 2)
    (Fin.addCases (fun i => (rightSlot i.succ).castAdd 2)
      (fun _ => (1 : Fin 2).natAdd ((n + 1) + ((n + 1) + 1))))

def Circuit.adder : (n : Nat) → Circuit (n + (n + 1)) (n + 1)
  | 0 => select (fun _ => 0)
  | n + 1 =>
    let stage := (select id).fanout (adderLow n)
    let tail := (adder n).relabel (adderTailMap n)
    let low := select (fun _ : Fin 1 => (0 : Fin 2).natAdd ((n + 1) + ((n + 1) + 1)))
    (stage.comp (tail.fanout low)).mapOutput (Fin.cases (Fin.last (n + 1)) Fin.castSucc)

/-- Every new carry is wired to the next full adder, with no duplicated prefix. -/
theorem adderTailMap_eval (n : Nat) (a b : Fin (n + 1) → Bool) (c : Bool) :
    Fin.append (adderInputs a b c) ((adderLow n).eval (adderInputs a b c)) ∘ adderTailMap n =
      adderInputs (fun i => a i.succ) (fun i => b i.succ)
        ((a 0 && b 0) || ((a 0 ^^ b 0) && c)) := by
  rw [adderLow_eval]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [adderTailMap, adderInputs, leftSlot, Fin.append]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [adderTailMap, adderInputs, rightSlot, Fin.append]
    · simp [adderTailMap, adderInputs, Fin.append]
      rfl

@[simp] theorem Circuit.eval_adder (n : Nat) (a b : Fin n → Bool) (c : Bool) :
    (adder n).eval (adderInputs a b c) = addBits a b c := by
  induction n generalizing c with
  | zero => funext i; simp [adder, adderInputs, addBits, Fin.append, Fin.addCases]
  | succ n ih =>
    simp only [adder, eval_mapOutput, eval_comp, eval_fanout, eval_select, eval_relabel]
    have ht := adderTailMap_eval n a b c
    simp only [Function.comp_id] at *
    rw [ht, ih]
    rw [adderLow_eval]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [addBits, Function.comp_apply, Fin.cases_zero]
      have hl : Fin.last (n + 1) = (0 : Fin 1).natAdd (n + 1) := by apply Fin.ext; simp
      rw [hl, Fin.append_right]
      change Fin.append (adderInputs a b c) _ ((0 : Fin 2).natAdd _) = _
      rw [Fin.append_right]
      rfl
    · simp [addBits, Function.comp_def, Fin.append, Fin.addCases, j.isLt]

@[simp] theorem Circuit.gates_adder (n : Nat) : (adder n).gates = 19 * n := by
  induction n with
  | zero => simp [adder]
  | succ n ih => simp [adder, adderLow, ih]; omega

/-- Exact addition, including its final carry, by a linear-sized NAND DAG. -/
theorem Circuit.adder_value (n : Nat) (a b : Fin n → Bool) (c : Bool) :
    wordValue ((adder n).eval (adderInputs a b c)) =
      wordValue a + wordValue b + bitValue c := by
  rw [eval_adder, addBits_value]

/-- Compile a fixed vector of independently selected one-bit outputs. -/
def Circuit.bundle {n : Nat} : {k : Nat} → (Fin k → Circuit n 1) → Circuit n k
  | 0, _ => select Fin.elim0
  | k + 1, c => (bundle (fun i => c i.castSucc)).fanout (c (Fin.last k))

@[simp] theorem Circuit.eval_bundle {n k : Nat} (cs : Fin k → Circuit n 1)
    (x : Fin n → Bool) (i : Fin k) : (bundle cs).eval x i = (cs i).eval x 0 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [bundle, eval_fanout]
      have hl : Fin.last k = (0 : Fin 1).natAdd k := by apply Fin.ext; simp
      rw [hl, Fin.append_right]
    · simp only [bundle, eval_fanout]
      change Fin.append _ _ (j.castAdd 1) = _
      rw [Fin.append_left, ih]

@[simp] theorem Circuit.gates_bundle {n k : Nat} (cs : Fin k → Circuit n 1) :
    (bundle cs).gates = ∑ i, (cs i).gates := by
  induction k with
  | zero => simp [bundle]
  | succ k ih => simp [bundle, ih, Fin.sum_univ_castSucc]

def Circuit.mapNot (n : Nat) : Circuit n n := bundle (fun i => not.relabel (fun _ => i))

@[simp] theorem Circuit.eval_mapNot (n : Nat) (x : Fin n → Bool) :
    (mapNot n).eval x = fun i => !(x i) := by funext i; simp [mapNot]

@[simp] theorem Circuit.gates_mapNot (n : Nat) : (mapNot n).gates = n := by simp [mapNot]

theorem wordValue_complement {n : Nat} (a : Fin n → Bool) :
    wordValue a + wordValue (fun i => !(a i)) = 2 ^ n - 1 := by
  induction n with
  | zero => simp [wordValue]
  | succ n ih =>
    have h := ih (fun i => a i.succ)
    have hp : 0 < 2 ^ n := by positivity
    simp only [wordValue, pow_succ]
    cases a 0 <;> simp [bitValue] <;> omega

theorem wordValue_last {n : Nat} (a : Fin (n + 1) → Bool) :
    wordValue a = wordValue (fun i => a i.castSucc) + 2 ^ n * bitValue (a (Fin.last n)) := by
  induction n with
  | zero => simp [wordValue]
  | succ n ih =>
    have h := ih (fun i => a i.succ)
    change bitValue (a 0) + 2 * wordValue (fun i => a i.succ) =
      (bitValue (a 0) + 2 * wordValue (fun i : Fin n => a i.castSucc.succ)) +
        2 ^ (n + 1) * bitValue (a (Fin.last (n + 1)))
    rw [h]
    change bitValue (a 0) + 2 * (wordValue (fun i : Fin n => a i.castSucc.succ) +
      2 ^ n * bitValue (a (Fin.last (n + 1)))) = _
    rw [pow_succ]
    ring

theorem last_true_iff {n : Nat} (a : Fin (n + 1) → Bool) :
    a (Fin.last n) = true ↔ 2 ^ n ≤ wordValue a := by
  have h := wordValue_last a
  have hl := wordValue_lt (fun i : Fin n => a i.castSucc)
  cases hb : a (Fin.last n) <;> simp [hb, bitValue] at h ⊢ <;> omega

/-- Unsigned comparison uses n inverter gates and the linear ripple adder.
The last input must be the already pinned one wire. -/
def Circuit.compareLE (n : Nat) : Circuit (n + (n + 1)) 1 :=
  (((mapNot n).relabel leftSlot).fanout
    (select (Fin.addCases rightSlot (fun _ : Fin 1 => carrySlot n)))).comp
      ((adder n).mapOutput (fun _ => Fin.last n))

@[simp] theorem Circuit.gates_compareLE (n : Nat) : (compareLE n).gates = 20 * n := by
  simp [compareLE]
  omega

theorem Circuit.eval_compareLE (n : Nat) (a b : Fin n → Bool) :
    (compareLE n).eval (adderInputs a b true) 0 = true ↔ wordValue a ≤ wordValue b := by
  have hi : Fin.append (fun i => !(a i))
      (adderInputs a b true ∘ Fin.addCases rightSlot (fun _ : Fin 1 => carrySlot n)) =
      adderInputs (fun i => !(a i)) b true := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [adderInputs, Fin.append]
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
        simp [adderInputs, rightSlot, carrySlot, Fin.append, Function.comp_def]
  simp only [compareLE, eval_comp, eval_mapOutput, Function.comp_apply, eval_fanout,
    eval_relabel, eval_mapNot, eval_select]
  have hl : adderInputs a b true ∘ leftSlot = a := by funext i; simp
  simp only [adderInputs_left]
  rw [hi, eval_adder, last_true_iff, addBits_value]
  have h := wordValue_complement a
  have hp : 0 < 2 ^ n := by positivity
  simp [bitValue]
  omega

end NuSeal.NandArithmetic
