import Theoretical.Compiler.CompilerCompCircuitArithmetic
import Theoretical.Primitives.KEStatementEncodingArithmetic

/-!
# Shared modular dot products using only finite NAND programs

The previous accumulator occurs once in each affine stage. Products and carry
bits are fully computed before reduction. The gate bound is linear in the
number of terms and quadratic in the public word width.
-/
namespace NuSeal.InnerMatrixEncryptionCircuit
open NandArithmetic CompilerCompCircuit
open scoped BigOperators

/-- Each pair is one product of two ordinary input-driven word circuits. -/
def dotCircuit {m : Nat} (zero one : Fin m) (w q : Nat) :
    List (Circuit m (w+1) × Circuit m (w+1)) → Circuit m (w+1)
  | [] => Circuit.select (fun _ => zero)
  | (a,b) :: rest => affineMod zero one w q (dotCircuit zero one w q rest) a b

def dotValue {m w : Nat} (q : Nat) (x : Fin m → Bool)
    (terms : List (Circuit m (w+1) × Circuit m (w+1))) : ZMod q :=
  (terms.map (fun p => (wordValue (p.1.eval x) : ZMod q) *
    (wordValue (p.2.eval x) : ZMod q))).sum

theorem dotCircuit_cast {m : Nat} (zero one : Fin m) (w q : Nat)
    (terms : List (Circuit m (w+1) × Circuit m (w+1)))
    (x : Fin m → Bool) (hz : x zero = false) (ho : x one = true)
    (hq : 0 < q) (hfit : q ≤ 2^w) :
    (wordValue ((dotCircuit zero one w q terms).eval x) : ZMod q) =
      dotValue q x terms := by
  induction terms with
  | nil => simp [dotCircuit, dotValue, Function.comp_def, hz]
  | cons p rest ih =>
    rcases p with ⟨a,b⟩
    rw [dotCircuit, affineMod_value _ _ _ _ _ _ _ _ hz ho hq hfit]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, ih,
      dotValue, List.map_cons, List.sum_cons]
    exact add_comm _ _

theorem dotCircuit_lt {m : Nat} (zero one : Fin m) (w q : Nat)
    (terms : List (Circuit m (w+1) × Circuit m (w+1)))
    (x : Fin m → Bool) (hz : x zero = false) (ho : x one = true)
    (hq : 0 < q) (hfit : q ≤ 2^w) :
    wordValue ((dotCircuit zero one w q terms).eval x) < q := by
  cases terms with
  | nil => simpa [dotCircuit, Function.comp_def, hz, wordValue_zero] using hq
  | cons p rest =>
    rcases p with ⟨a,b⟩
    rw [dotCircuit, affineMod_value _ _ _ _ _ _ _ _ hz ho hq hfit]
    exact Nat.mod_lt _ hq

theorem dotCircuit_value {m : Nat} (zero one : Fin m) (w q : Nat)
    (terms : List (Circuit m (w+1) × Circuit m (w+1)))
    (x : Fin m → Bool) (hz : x zero = false) (ho : x one = true)
    (hq : 0 < q) (hfit : q ≤ 2^w) :
    wordValue ((dotCircuit zero one w q terms).eval x) = (dotValue q x terms).val := by
  have h := congrArg ZMod.val (dotCircuit_cast zero one w q terms x hz ho hq hfit)
  rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (dotCircuit_lt zero one w q terms x hz ho hq hfit)] at h

theorem dotCircuit_eval {m : Nat} (zero one : Fin m) (w q : Nat)
    (terms : List (Circuit m (w+1) × Circuit m (w+1)))
    (x : Fin m → Bool) (hz : x zero = false) (ho : x one = true)
    (hq : 0 < q) (hfit : q ≤ 2^w) :
    (dotCircuit zero one w q terms).eval x =
      KEStatementEncoding.encodeNat (w+1) (dotValue q x terms).val := by
  rw [← KEStatementEncoding.encodeNat_decodeNat ((dotCircuit zero one w q terms).eval x),
    KEStatementEncoding.decodeNat_eq_wordValue,
    dotCircuit_value zero one w q terms x hz ho hq hfit]

/-- This budget counts every operand DAG and every actual affine stage. -/
theorem dotCircuit_gates_le {m : Nat} (zero one : Fin m) (w q : Nat)
    (terms : List (Circuit m (w+1) × Circuit m (w+1))) (d : Nat)
    (hd : ∀ p ∈ terms, p.1.gates + p.2.gates ≤ d) :
    (dotCircuit zero one w q terms).gates ≤ terms.length * (affineGateBound w + d) := by
  induction terms with
  | nil => simp [dotCircuit]
  | cons p rest ih =>
    rcases p with ⟨a,b⟩
    have hp := hd (a,b) (by simp)
    have hr := ih (fun p h => hd p (List.mem_cons_of_mem _ h))
    have ha := affineMod_gates_le zero one w q (dotCircuit zero one w q rest) a b
    simp only [dotCircuit, List.length_cons]
    nlinarith

/-- A public integer constant is reduced once in circuit construction. -/
def constantWord {m : Nat} (one : Fin m) (w q v : Nat) : Circuit m (w+1) :=
  Circuit.constWord one (w+1) (v % q)

@[simp] theorem constantWord_gates {m : Nat} (one : Fin m) (w q v : Nat) :
    (constantWord one w q v).gates = 1 := by simp [constantWord]

theorem constantWord_cast {m : Nat} (one : Fin m) (w q v : Nat)
    (x : Fin m → Bool) (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w) :
    (wordValue ((constantWord one w q v).eval x) : ZMod q) = (v : ZMod q) := by
  rw [constantWord, Circuit.constWord_value _ _ _ _ ho
    ((Nat.mod_lt _ hq).trans_le (hfit.trans (by simp [pow_succ])))]
  exact ZMod.natCast_mod _ _

/-- One dynamic Boolean message followed by physically selected zero wires. -/
def bitWord {m : Nat} (zero bit : Fin m) (w : Nat) : Circuit m (w+1) :=
  Circuit.select (Fin.cases bit (fun _ => zero))

@[simp] theorem bitWord_gates {m : Nat} (zero bit : Fin m) (w : Nat) :
    (bitWord zero bit w).gates = 0 := rfl

theorem bitWord_value {m : Nat} (zero bit : Fin m) (w : Nat)
    (x : Fin m → Bool) (hz : x zero = false) :
    wordValue ((bitWord zero bit w).eval x) = bitValue (x bit) := by
  have he : (bitWord zero bit w).eval x = Fin.cases (x bit) (fun _ => false) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [bitWord, hz]
  rw [he]
  simp [wordValue]

end NuSeal.InnerMatrixEncryptionCircuit
