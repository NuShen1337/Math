import Theoretical.Compiler.CompilerTagCircuitGenerated

/-!
# NAND selection at a computed inverse tag rank

The multiplexer scans explicit equality tests against each public index. It
neither sorts in a callback nor assumes that tags are distinct. Its deliberately
simple duplication of the rank DAG is fully charged below.
-/
namespace NuSeal.CompilerSignedPayload
open NandArithmetic
open scoped BigOperators

/-- An OR of the equality-gated candidate bits, written using NAND and AND. -/
def pinnedSelectBit {m n : Nat} (one : Fin m) (rank : Circuit m n)
    (slots : Fin n → Fin m) : Circuit m 1 :=
  (Circuit.all one (fun j =>
    ((Circuit.checkEQ one rank (Circuit.constWord one n j.val)).fanout
      (Circuit.select (fun _ : Fin 1 => slots j))).comp Circuit.nand)).comp Circuit.not

theorem pinnedSelectBit_eval {m n : Nat} (one : Fin m) (rank : Circuit m n)
    (slots : Fin n → Fin m) (x : Fin m → Bool) (ho : x one = true)
    (k : Fin n) (hr : wordValue (rank.eval x) = k.val) :
    (pinnedSelectBit one rank slots).eval x 0 = x (slots k) := by
  classical
  have he (j : Fin n) :
      (Circuit.checkEQ one rank (Circuit.constWord one n j.val)).eval x 0 = true ↔ j = k := by
    rw [Circuit.eval_checkEQ _ _ _ _ ho,
      Circuit.constWord_value _ _ _ _ ho (j.isLt.trans (Nat.lt_two_pow_self)), hr]
    exact ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩
  have hn (j : Fin n) :
      (((Circuit.checkEQ one rank (Circuit.constWord one n j.val)).fanout
        (Circuit.select (fun _ : Fin 1 => slots j))).comp Circuit.nand).eval x 0 = true ↔
          ¬ (j = k ∧ x (slots j) = true) := by
    rw [Circuit.eval_comp, Circuit.eval_nand, Circuit.eval_fanout, Circuit.eval_select]
    change (!( (Circuit.checkEQ one rank (Circuit.constWord one n j.val)).eval x 0 &&
      x (slots j))) = true ↔ _
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    simp only [ne_eq, Bool.and_eq_true, he]
  apply Bool.eq_iff_iff.mpr
  rw [pinnedSelectBit, Circuit.eval_comp, Circuit.eval_not, Bool.not_eq_true', Bool.eq_false_iff]
  simp only [ne_eq, Circuit.eval_all _ _ _ ho, hn]
  constructor
  · intro h
    by_cases hx : x (slots k) = true
    · exact hx
    · exact False.elim (h (fun j hj => hx (hj.1 ▸ hj.2)))
  · intro hx h
    exact h k ⟨rfl, hx⟩

@[simp] theorem pinnedSelectBit_gates {m n : Nat} (one : Fin m) (rank : Circuit m n)
    (slots : Fin n → Fin m) :
    (pinnedSelectBit one rank slots).gates = n * (2 * rank.gates + 40 * n + 7) + 1 := by
  simp [pinnedSelectBit]
  ring

/-- Ordinary inputs supply their own constants from an unrestricted seed. -/
def selectBit {m n : Nat} (seed : Fin m) (rank : Circuit m n)
    (slots : Fin n → Fin m) : Circuit m 1 :=
  ((Circuit.select id).fanout (KESelectorCircuit.constants seed)).comp
    (pinnedSelectBit (KESelectorCircuit.one m) (rank.relabel (fun j => j.castAdd 2))
      (fun j => (slots j).castAdd 2))

theorem selectBit_eval {m n : Nat} (seed : Fin m) (rank : Circuit m n)
    (slots : Fin n → Fin m) (x : Fin m → Bool)
    (k : Fin n) (hr : wordValue (rank.eval x) = k.val) :
    (selectBit seed rank slots).eval x 0 = x (slots k) := by
  simp only [selectBit, Circuit.eval_comp, Circuit.eval_fanout, Circuit.eval_select,
    Function.comp_id, KESelectorCircuit.constants_eval]
  change (pinnedSelectBit _ _ _).eval (KESelectorCircuit.pinned x) 0 = _
  rw [pinnedSelectBit_eval _ _ _ _ (KESelectorCircuit.pinned_one x) k]
  · exact KESelectorCircuit.pinned_left x _
  · simpa [Function.comp_def] using hr

@[simp] theorem selectBit_gates {m n : Nat} (seed : Fin m) (rank : Circuit m n)
    (slots : Fin n → Fin m) :
    (selectBit seed rank slots).gates = n * (2 * rank.gates + 40 * n + 7) + 4 := by
  simp [selectBit]
  omega

/-- Select every bit of a word at the same computed rank. -/
def selectWord {m n w : Nat} (seed : Fin m) (rank : Circuit m n)
    (slots : Fin n → Fin w → Fin m) : Circuit m w :=
  Circuit.bundle (fun b => selectBit seed rank (fun j => slots j b))

theorem selectWord_eval {m n w : Nat} (seed : Fin m) (rank : Circuit m n)
    (slots : Fin n → Fin w → Fin m) (x : Fin m → Bool)
    (k : Fin n) (hr : wordValue (rank.eval x) = k.val) :
    (selectWord seed rank slots).eval x = x ∘ slots k := by
  funext b
  simp only [selectWord, Circuit.eval_bundle, Function.comp_apply]
  exact selectBit_eval seed rank _ x k hr

@[simp] theorem selectWord_gates {m n w : Nat} (seed : Fin m) (rank : Circuit m n)
    (slots : Fin n → Fin w → Fin m) :
    (selectWord seed rank slots).gates = w * (n * (2 * rank.gates + 40 * n + 7) + 4) := by
  simp [selectWord]

end NuSeal.CompilerSignedPayload
