import Theoretical.Compiler.CompilerTagRank
import Theoretical.Primitives.KEStatementEncodingArithmetic
import Theoretical.Circuits.KESelectorCircuit
import Theoretical.Circuits.NandTM2FramingResources

/-!
# Explicit NAND rank counting for the original tag selection order

Tag words are compared in little-endian interpretation. Equal tags are ordered
by original column index. Counting smaller tag/index keys yields the inverse
of the original selection permutation (connected in `CompilerTagRank`).
Every arithmetic operation below is a shared finite NAND DAG. An unrestricted
existing input bit supplies constants through three NAND gates.
-/
namespace NuSeal.CompilerTagCircuit
open NandArithmetic
open scoped BigOperators

/-- Exact population count, with a growing word and a ripple adder at every step.
The output has `k` bits, deliberately larger than the minimal binary width. -/
def countCircuit {m : Nat} (zero : Fin m) :
    {k : Nat} → (Fin k → Circuit m 1) → Circuit m k
  | 0, _ => Circuit.select Fin.elim0
  | k + 1, cs =>
      ((countCircuit zero (fun j => cs j.castSucc)).fanout
        ((Circuit.select (fun _ : Fin k => zero)).fanout (cs (Fin.last k)))).comp
          (Circuit.adder k)

theorem countCircuit_value {m k : Nat} (zero : Fin m)
    (cs : Fin k → Circuit m 1) (x : Fin m → Bool) (hz : x zero = false) :
    wordValue ((countCircuit zero cs).eval x) = ∑ j, bitValue ((cs j).eval x 0) := by
  induction k with
  | zero => simp [wordValue]
  | succ k ih =>
    simp only [countCircuit, Circuit.eval_comp, Circuit.eval_fanout,
      Circuit.eval_select, Function.comp_def, hz]
    have he : (cs (Fin.last k)).eval x =
        (fun _ : Fin 1 => (cs (Fin.last k)).eval x 0) := by
      funext i
      congr 1
      exact Subsingleton.elim _ _
    rw [he]
    change wordValue ((Circuit.adder k).eval (adderInputs
      ((countCircuit zero (fun j => cs j.castSucc)).eval x)
      (fun _ => false) ((cs (Fin.last k)).eval x 0))) = _
    rw [Circuit.adder_value, wordValue_false, Nat.add_zero, ih,
      Fin.sum_univ_castSucc]

theorem countCircuit_gates {m k : Nat} (zero : Fin m)
    (cs : Fin k → Circuit m 1) :
    (countCircuit zero cs).gates = (∑ j, (cs j).gates) + 19 * (k * (k - 1) / 2) := by
  induction k with
  | zero => simp [countCircuit]
  | succ k ih =>
    simp only [countCircuit, Circuit.gates_comp, Circuit.gates_fanout,
      Circuit.gates_select, Circuit.gates_adder, zero_add, ih,
      Fin.sum_univ_castSucc]
    have h : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have he : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        rw [he, Nat.add_mul_div_left _ _ (by decide)]
    rw [h]
    omega

/-- Compare two tags with the original-index tie rule baked into the finite DAG.
For `j < i`, equality counts; otherwise the reversed ≤ test is negated. -/
def smallerCircuit {m n w : Nat} (one : Fin m)
    (tags : Fin n → Fin w → Fin m) (j i : Fin n) : Circuit m 1 :=
  if j.val < i.val then
    Circuit.checkLE one (Circuit.select (tags j)) (Circuit.select (tags i))
  else
    (Circuit.checkLE one (Circuit.select (tags i)) (Circuit.select (tags j))).comp Circuit.not

theorem smallerCircuit_eval {m n w : Nat} (one : Fin m)
    (tags : Fin n → Fin w → Fin m) (j i : Fin n)
    (x : Fin m → Bool) (ho : x one = true) :
    (smallerCircuit one tags j i).eval x 0 = true ↔
      wordValue (x ∘ tags j) < wordValue (x ∘ tags i) ∨
        (wordValue (x ∘ tags j) = wordValue (x ∘ tags i) ∧ j.val < i.val) := by
  unfold smallerCircuit
  split_ifs with h
  · rw [Circuit.eval_checkLE _ _ _ _ ho]
    simp only [Circuit.eval_select]
    omega
  · simp only [Circuit.eval_comp, Circuit.eval_not, Bool.not_eq_true']
    rw [Bool.eq_false_iff]
    simp only [ne_eq, Circuit.eval_checkLE _ _ _ _ ho, Circuit.eval_select]
    omega

theorem smallerCircuit_gates_le {m n w : Nat} (one : Fin m)
    (tags : Fin n → Fin w → Fin m) (j i : Fin n) :
    (smallerCircuit one tags j i).gates ≤ 20 * w + 1 := by
  unfold smallerCircuit
  split_ifs <;> simp

/-- Rank counter over already pinned zero and one wires. -/
def pinnedRankCircuit {m n w : Nat} (zero one : Fin m)
    (tags : Fin n → Fin w → Fin m) (i : Fin n) : Circuit m n :=
  countCircuit zero (fun j => smallerCircuit one tags j i)

/-- No privileged constant inputs: both constants come from the actual seed. -/
def rankCircuit {m n w : Nat} (seed : Fin m)
    (tags : Fin n → Fin w → Fin m) (i : Fin n) : Circuit m n :=
  ((Circuit.select id).fanout (KESelectorCircuit.constants seed)).comp
    (pinnedRankCircuit (KESelectorCircuit.zero m) (KESelectorCircuit.one m)
      (fun j b => (tags j b).castAdd 2) i)

/-- The finite lower-key count, expressed without a sorting primitive. -/
def rankValue {n w : Nat} (tags : Fin n → Fin w → Bool) (i : Fin n) : Nat :=
  (Finset.univ.filter (fun j =>
    wordValue (tags j) < wordValue (tags i) ∨
      (wordValue (tags j) = wordValue (tags i) ∧ j.val < i.val))).card

theorem pinnedRankCircuit_value {m n w : Nat} (zero one : Fin m)
    (tags : Fin n → Fin w → Fin m) (i : Fin n) (x : Fin m → Bool)
    (hz : x zero = false) (ho : x one = true) :
    wordValue ((pinnedRankCircuit zero one tags i).eval x) =
      rankValue (fun j => x ∘ tags j) i := by
  rw [pinnedRankCircuit, countCircuit_value _ _ _ hz]
  simp only [rankValue, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  have he := smallerCircuit_eval one tags j i x ho
  by_cases h : (smallerCircuit one tags j i).eval x 0 = true
  · change bitValue ((smallerCircuit one tags j i).eval x 0) =
      if wordValue (x ∘ tags j) < wordValue (x ∘ tags i) ∨
        (wordValue (x ∘ tags j) = wordValue (x ∘ tags i) ∧ j.val < i.val) then 1 else 0
    simp only [bitValue, h, ite_true, ite_eq_left (he.mp h)]
  · have hf : (smallerCircuit one tags j i).eval x 0 = false := Bool.eq_false_iff.mpr h
    have hn := not_iff_not.mpr he |>.mp h
    change bitValue ((smallerCircuit one tags j i).eval x 0) = if wordValue (x ∘ tags j) < wordValue (x ∘ tags i) ∨ (wordValue (x ∘ tags j) = wordValue (x ∘ tags i) ∧ j.val < i.val) then 1 else 0
    simp only [bitValue, hf, Bool.false_eq_true, ite_false, ite_eq_right hn]

theorem rankCircuit_value {m n w : Nat} (seed : Fin m)
    (tags : Fin n → Fin w → Fin m) (i : Fin n) (x : Fin m → Bool) :
    wordValue ((rankCircuit seed tags i).eval x) = rankValue (fun j => x ∘ tags j) i := by
  simp only [rankCircuit, Circuit.eval_comp, Circuit.eval_fanout, Circuit.eval_select,
    Function.comp_id, KESelectorCircuit.constants_eval]
  change wordValue ((pinnedRankCircuit _ _ _ i).eval (KESelectorCircuit.pinned x)) = _
  rw [pinnedRankCircuit_value _ _ _ _ _ (KESelectorCircuit.pinned_zero x)
    (KESelectorCircuit.pinned_one x)]
  congr 1
  funext j b
  exact KESelectorCircuit.pinned_left x (tags j b)

def gateBound (n w : Nat) : Nat := 3 + n * (20 * w + 1) + 19 * n ^ 2

theorem pinnedRankCircuit_gates_le {m n w : Nat} (zero one : Fin m)
    (tags : Fin n → Fin w → Fin m) (i : Fin n) :
    (pinnedRankCircuit zero one tags i).gates ≤ n * (20 * w + 1) + 19 * n ^ 2 := by
  rw [pinnedRankCircuit, countCircuit_gates]
  have hs : (∑ j, (smallerCircuit one tags j i).gates) ≤ n * (20 * w + 1) := by
    calc
      _ ≤ ∑ _j : Fin n, (20 * w + 1) :=
        Finset.sum_le_sum (fun j _ => smallerCircuit_gates_le one tags j i)
      _ = _ := by simp
  have hd : n * (n - 1) / 2 ≤ n ^ 2 := by
    exact (Nat.div_le_self _ _).trans (by simpa [pow_two] using (Nat.mul_le_mul_left n (Nat.sub_le n 1)))
  omega

theorem rankCircuit_gates_le {m n w : Nat} (seed : Fin m)
    (tags : Fin n → Fin w → Fin m) (i : Fin n) :
    (rankCircuit seed tags i).gates ≤ gateBound n w := by
  simp only [rankCircuit, Circuit.gates_comp, Circuit.gates_fanout,
    Circuit.gates_select, KESelectorCircuit.constants_gates, zero_add]
  have h := pinnedRankCircuit_gates_le (KESelectorCircuit.zero m) (KESelectorCircuit.one m)
    (fun j b => (tags j b).castAdd 2) i
  unfold gateBound
  omega

/-- The low-first circuit word convention agrees exactly with `readWord`,
including arbitrary offsets and the parser's zero-on-missing-bit behavior. -/
theorem wordValue_readWord (bits : List Bool) (offset w : Nat) :
    wordValue (fun b : Fin w => bits[offset + b.val]?.getD false) =
      Compiler.readWord bits offset w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [wordValue_last]
    change wordValue (fun b : Fin w => bits[offset + b.val]?.getD false) +
      2 ^ w * bitValue (bits[offset + w]?.getD false) = _
    rw [ih, Compiler.readWord]
    cases bits[offset + w]?.getD false <;> simp [bitValue]

/-- The counter returns the inverse, rather than the sorted-to-original map. -/
theorem rankCircuit_inverse {m n w : Nat} (seed : Fin m)
    (tags : Fin n → Fin w → Fin m) (i : Fin n) (x : Fin m → Bool) :
    wordValue ((rankCircuit seed tags i).eval x) =
      ((Compiler.tagPermutation (fun j => wordValue (x ∘ tags j))).symm i).val := by
  rw [rankCircuit_value]
  exact (Compiler.tagPermutation_symm_val_eq_lex_rank _ i).symm

/-- Canonical `n`-bit representation of the original column's inverse position. -/
def inverseBits {m n w : Nat} (tags : Fin n → Fin w → Fin m)
    (i : Fin n) (x : Fin m → Bool) : Fin n → Bool :=
  KEStatementEncoding.encodeNat n
    ((Compiler.tagPermutation (fun j => wordValue (x ∘ tags j))).symm i).val

theorem rankCircuit_eval {m n w : Nat} (seed : Fin m)
    (tags : Fin n → Fin w → Fin m) (i : Fin n) (x : Fin m → Bool) :
    (rankCircuit seed tags i).eval x = inverseBits tags i x := by
  rw [← KEStatementEncoding.encodeNat_decodeNat ((rankCircuit seed tags i).eval x),
    KEStatementEncoding.decodeNat_eq_wordValue, rankCircuit_inverse]
  rfl

/-- All inverse words in original-column-major order. The deliberately simple
bundle replicates each counter `n` times; its still-polynomial duplication is
fully charged by `ranksCircuit_gates_le`. -/
def ranksCircuit {m n w : Nat} (seed : Fin n → Fin m)
    (tags : Fin n → Fin w → Fin m) : Circuit m (n * n) :=
  Circuit.bundle (fun p =>
    (rankCircuit (seed (finProdFinEquiv.symm p).1) tags (finProdFinEquiv.symm p).1).mapOutput
      (fun _ : Fin 1 => (finProdFinEquiv.symm p).2))

def allInverseBits {m n w : Nat} (tags : Fin n → Fin w → Fin m)
    (x : Fin m → Bool) : Fin (n * n) → Bool :=
  fun p => inverseBits tags (finProdFinEquiv.symm p).1 x (finProdFinEquiv.symm p).2

theorem ranksCircuit_eval {m n w : Nat} (seed : Fin n → Fin m)
    (tags : Fin n → Fin w → Fin m) (x : Fin m → Bool) :
    (ranksCircuit seed tags).eval x = allInverseBits tags x := by
  funext p
  simp [ranksCircuit, allInverseBits, rankCircuit_eval]

theorem ranksCircuit_word {m n w : Nat} (seed : Fin n → Fin m)
    (tags : Fin n → Fin w → Fin m) (i : Fin n) (x : Fin m → Bool) :
    wordValue (fun b : Fin n => (ranksCircuit seed tags).eval x (finProdFinEquiv (i,b))) =
      ((Compiler.tagPermutation (fun j => wordValue (x ∘ tags j))).symm i).val := by
  have he : (fun b : Fin n => (ranksCircuit seed tags).eval x (finProdFinEquiv (i,b))) =
      (rankCircuit (seed i) tags i).eval x := by
    funext b
    simp only [ranksCircuit, Circuit.eval_bundle, Circuit.eval_mapOutput,
      Function.comp_apply, Equiv.symm_apply_apply]
  rw [he, rankCircuit_inverse]

theorem ranksCircuit_gates_le {m n w : Nat} (seed : Fin n → Fin m)
    (tags : Fin n → Fin w → Fin m) :
    (ranksCircuit seed tags).gates ≤ (n * n) * gateBound n w := by
  simp only [ranksCircuit, Circuit.gates_bundle, Circuit.gates_mapOutput]
  calc
    _ ≤ ∑ _p : Fin (n * n), gateBound n w :=
      Finset.sum_le_sum (fun p _ => rankCircuit_gates_le _ _ _)
    _ = _ := by simp

end NuSeal.CompilerTagCircuit
