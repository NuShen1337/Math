import Theoretical.Source.SourceCircuitCompiler
import Theoretical.Source.SourceObfuscation

/-! # Unrestricted point predicates as linear NAND circuits

The target is an arbitrary word of the exact raw length. In particular it need
not encode any source coefficient witness, and length zero is supported.
-/
namespace NuSeal.SourcePaddingCircuit
open NandArithmetic SourceEncoding
open scoped BigOperators

/-- Compare one raw input coordinate with one fixed target bit. -/
def pointBit {ell : Nat} (p : BinaryWord ell) (i : Fin ell) : Circuit (ell + 2) 1 :=
  if bitToBool (p i) then Circuit.select (fun _ => i.castAdd 2)
  else Circuit.not.relabel (fun _ => i.castAdd 2)

/-- Conjunction over precisely the unrestricted raw word, including the empty word. -/
def pointCircuit {ell : Nat} (p : BinaryWord ell) : Circuit (ell + 2) 1 :=
  Circuit.all ((1 : Fin 2).natAdd ell) (pointBit p)

theorem bitToBool_injective : Function.Injective bitToBool := by
  intro a b h
  have := congrArg boolToBit h
  simpa only [boolToBit_bitToBool] using this

theorem pointBit_eval {ell : Nat} (p u : BinaryWord ell) (i : Fin ell) :
    (pointBit p i).eval
      (Fin.append (fun j => bitToBool (u j)) (fun j : Fin 2 => j.val == 1)) 0 = true ↔
      u i = p i := by
  have he : (bitToBool (u i) = bitToBool (p i)) ↔ u i = p i :=
    bitToBool_injective.eq_iff
  cases hp : bitToBool (p i) <;> cases hu : bitToBool (u i) <;>
    simp [pointBit, hp, hu, Fin.append, Function.comp_def] at he ⊢ <;> exact he

/-- Internal false/true pins give exact point semantics on all raw inputs. -/
theorem pointCircuit_eval {ell : Nat} (p u : BinaryWord ell) :
    (pointCircuit p).eval
      (Fin.append (fun j => bitToBool (u j)) (fun j : Fin 2 => j.val == 1)) 0 =
      pointVerifier p u := by
  apply Bool.eq_iff_iff.mpr
  rw [pointCircuit, Circuit.eval_all]
  · simp only [pointBit_eval, pointVerifier, decide_eq_true_eq]
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  · simp

theorem pointBit_gates_le {ell : Nat} (p : BinaryWord ell) (i : Fin ell) :
    (pointBit p i).gates ≤ 1 := by
  unfold pointBit
  split <;> simp

/-- At most one negation and two conjunction NANDs per raw bit. -/
theorem pointCircuit_gates_le {ell : Nat} (p : BinaryWord ell) :
    (pointCircuit p).gates ≤ 3 * ell := by
  rw [pointCircuit, Circuit.gates_all]
  have h := Finset.sum_le_sum (fun (i : Fin ell) (_ : i ∈ Finset.univ) => pointBit_gates_le p i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  omega

/-- Even an empty point word is accepted, using the internally supplied one pin. -/
theorem pointCircuit_empty (p u : BinaryWord 0) :
    (pointCircuit p).eval
      (Fin.append (fun j => bitToBool (u j)) (fun j : Fin 2 => j.val == 1)) 0 = true := by
  rw [pointCircuit_eval]
  simp [pointVerifier, Subsingleton.elim u p]

end NuSeal.SourcePaddingCircuit
