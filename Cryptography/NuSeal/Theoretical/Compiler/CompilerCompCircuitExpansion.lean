import Theoretical.Compiler.CompilerCompCircuitArithmetic
import Theoretical.Compiler.CompilerExpansion

set_option backward.isDefEq.respectTransparency false

/-!
# Actual all-coefficient scalar expansion as polynomial NAND arithmetic

Multiplication by each of the 256 fixed basis monomials is a public linear map
on coefficients. Its constants below are derived from the genuine quotient
power basis. Only these descriptor-independent numerical constants are compiled
into the circuit; arbitrary matrix coefficients remain ordinary input words.
The constant generator is nonuniform, as is the surrounding fixed-parameter
circuit model. No matrix, descriptor, or random-tape value is compiled away.
-/
noncomputable section
namespace NuSeal.CompilerCompCircuit
open NandArithmetic RingEncoding
open scoped BigOperators

/-- Fixed quotient multiplication constants, independent of every matrix input. -/
def basisAction {q d : Nat} [Fact (1 < q)] (hd : 0 < d) (k l j : Fin d) : ZMod q :=
  coeffEquiv hd ((AdjoinRoot.root (modulus q d)^j.val) *
    (AdjoinRoot.root (modulus q d)^l.val)) k

/-- The quotient's proved power basis derives the actual expansion formula. -/
theorem coefficient_basis_action {q d : Nat} [Fact (1 < q)] (hd : 0 < d)
    (a : Rq q d) (k l : Fin d) :
    coeffEquiv hd (a * AdjoinRoot.root (modulus q d)^l.val) k =
      ∑ j : Fin d, coeffEquiv hd a j * basisAction hd k l j := by
  have ha : (∑ j : Fin d, coeffEquiv hd a j • AdjoinRoot.root (modulus q d)^j.val) = a := by
    simpa only [coeffEquiv, coeffBasis_apply] using (coeffBasis (q := q) hd).sum_equivFun a
  conv_lhs => rw [← ha]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, Finset.sum_apply,
    LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul, basisAction]

def expansionWidth (w d : Nat) : Nat := (w+1)+(w+1)+d

/-- One exact full product, then zero extension for a carry-safe serial sum. -/
def linearTerm {m d : Nat} (zero one : Fin m) (w q : Nat) (factors : Fin d → ZMod q)
    (slots : Fin d → Fin (w+1) → Fin m) (j : Fin d) : Circuit m (expansionWidth w d) :=
  extendWord zero (multiplyWords zero (Circuit.select (slots j))
    (Circuit.constWord one (w+1) (factors j).val)) d

/-- Serial full-precision summation followed by actual binary long division. -/
def linearResidueWord {m d : Nat} (zero one : Fin m) (w q : Nat)
    (factors : Fin d → ZMod q) (slots : Fin d → Fin (w+1) → Fin m) : Circuit m (w+1) :=
  Circuit.modWord one (Circuit.sumWords one (linearTerm zero one w q factors slots)) w q

theorem linearTerm_value {m d : Nat} (zero one : Fin m) (w q : Nat)
    (factors : Fin d → ZMod q) (slots : Fin d → Fin (w+1) → Fin m)
    (x : Fin m → Bool) (hz : x zero = false) (ho : x one = true)
    (hq : 0 < q) (hfit : q ≤ 2^w) (j : Fin d) :
    wordValue ((linearTerm zero one w q factors slots j).eval x) =
      wordValue (x ∘ slots j)*(factors j).val := by
  let : NeZero q := ⟨by omega⟩
  rw [linearTerm, extendWord_value _ _ _ _ hz, multiplyWords_value _ _ _ _ hz,
    Circuit.eval_select, Circuit.constWord_value _ _ _ _ ho]
  exact (ZMod.val_lt _).trans_le (hfit.trans (by simp [pow_succ]))

theorem linearResidueWord_value {m d : Nat} (zero one : Fin m) (w q : Nat)
    (factors : Fin d → ZMod q) (slots : Fin d → Fin (w+1) → Fin m)
    (x : Fin m → Bool) (hz : x zero = false) (ho : x one = true)
    (hq : 0 < q) (hfit : q ≤ 2^w) :
    wordValue ((linearResidueWord zero one w q factors slots).eval x) =
      (∑ j, wordValue (x ∘ slots j)*(factors j).val) % q := by
  let : NeZero q := ⟨by omega⟩
  have ht (j : Fin d) := linearTerm_value zero one w q factors slots x hz ho hq hfit j
  have hsum : (∑ j, wordValue ((linearTerm zero one w q factors slots j).eval x)) <
      2^(expansionWidth w d) := by
    apply sum_lt_pow_width _ (b := (w+1)+(w+1)) _ (by rfl)
    intro j
    rw [ht, pow_add]
    exact Nat.mul_lt_mul'' (wordValue_lt _)
      ((ZMod.val_lt _).trans_le (hfit.trans (by simp [pow_succ])))
  rw [linearResidueWord, Circuit.modWord_value _ _ _ _ _ ho hq hfit,
    Circuit.sumWords_value _ _ _ ho hsum]
  simp only [ht]

theorem linearResidueWord_cast {m d : Nat} (zero one : Fin m) (w q : Nat)
    (factors : Fin d → ZMod q) (slots : Fin d → Fin (w+1) → Fin m)
    (x : Fin m → Bool) (hz : x zero = false) (ho : x one = true)
    (hq : 0 < q) (hfit : q ≤ 2^w) :
    (wordValue ((linearResidueWord zero one w q factors slots).eval x) : ZMod q) =
      ∑ j, (wordValue (x ∘ slots j) : ZMod q)*factors j := by
  let : NeZero q := ⟨by omega⟩
  rw [linearResidueWord_value _ _ _ _ _ _ _ hz ho hq hfit, ZMod.natCast_mod]
  simp only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]

/-- A conservative polynomial bound charges all d exact multipliers and the
shared accumulator. No prefix expression is expanded into multiple copies. -/
def expansionGateBound (w d : Nat) : Nat :=
  d*(1+21*(w+1)*((w+1)+(w+1)+1)+1+19*expansionWidth w d)+2+
    expansionWidth w d*(48*(w+1)+2)

theorem linearResidueWord_gates_le {m d : Nat} (zero one : Fin m) (w q : Nat)
    (factors : Fin d → ZMod q) (slots : Fin d → Fin (w+1) → Fin m) :
    (linearResidueWord zero one w q factors slots).gates ≤ expansionGateBound w d := by
  have ht (j : Fin d) : (linearTerm zero one w q factors slots j).gates ≤
      1+21*(w+1)*((w+1)+(w+1)+1) := by
    rw [linearTerm, extendWord_gates]
    simpa only [Circuit.gates_select, Circuit.gates_constWord, Nat.zero_add] using
      multiplyWords_gates_le zero (Circuit.select (slots j)) (Circuit.constWord one (w+1) (factors j).val)
  have hs := Circuit.gates_sumWords_le one (linearTerm zero one w q factors slots) _ ht
  rw [linearResidueWord, Circuit.gates_modWord]
  unfold expansionGateBound
  omega

/-- Expand one coefficient `(k,l)` of a quotient entry from its actual d input words. -/
def scalarEntryCircuit {m d q : Nat} [Fact (1 < q)] (hd : 0 < d)
    (zero one : Fin m) (w : Nat) (slots : Fin d → Fin (w+1) → Fin m) (k l : Fin d) :
    Circuit m (w+1) := linearResidueWord zero one w q (basisAction hd k l) slots

/-- This computes the full negacyclic scalar coefficient, including all
cross-degree terms of arbitrary nonconstant filler entries. -/
theorem scalarEntryCircuit_cast {m d q : Nat} [Fact (1 < q)] (hd : 0 < d)
    (zero one : Fin m) (w : Nat) (slots : Fin d → Fin (w+1) → Fin m) (k l : Fin d)
    (x : Fin m → Bool) (hz : x zero = false) (ho : x one = true) (hfit : q ≤ 2^w)
    (a : Rq q d) (ha : ∀ j, (wordValue (x ∘ slots j) : ZMod q) = coeffEquiv hd a j) :
    (wordValue ((scalarEntryCircuit (q := q) hd zero one w slots k l).eval x) : ZMod q) =
      coeffEquiv hd (a * AdjoinRoot.root (modulus q d)^l.val) k := by
  have hq : 0 < q := lt_trans Nat.zero_lt_one (Fact.out : 1 < q)
  rw [scalarEntryCircuit, linearResidueWord_cast _ _ _ _ _ _ _ hz ho hq hfit]
  simp only [ha]
  exact (coefficient_basis_action hd a k l).symm

/-- The emitted natural word is the precise canonical integer representative
used by CompilerExpansion.integerMatrix, not merely a congruent residue. -/
theorem scalarEntryCircuit_value {m d q : Nat} [Fact (1 < q)] (hd : 0 < d)
    (zero one : Fin m) (w : Nat) (slots : Fin d → Fin (w+1) → Fin m) (k l : Fin d)
    (x : Fin m → Bool) (hz : x zero = false) (ho : x one = true) (hfit : q ≤ 2^w)
    (a : Rq q d) (ha : ∀ j, (wordValue (x ∘ slots j) : ZMod q) = coeffEquiv hd a j) :
    wordValue ((scalarEntryCircuit (q := q) hd zero one w slots k l).eval x) =
      (coeffEquiv hd (a * AdjoinRoot.root (modulus q d)^l.val) k).val := by
  have hq : 0 < q := lt_trans Nat.zero_lt_one (Fact.out : 1 < q)
  have he := congrArg ZMod.val (scalarEntryCircuit_cast hd zero one w slots k l x hz ho hfit a ha)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt] at he
  · exact he
  · rw [scalarEntryCircuit, linearResidueWord_value _ _ _ _ _ _ _ hz ho hq hfit]
    exact Nat.mod_lt _ hq

end NuSeal.CompilerCompCircuit
