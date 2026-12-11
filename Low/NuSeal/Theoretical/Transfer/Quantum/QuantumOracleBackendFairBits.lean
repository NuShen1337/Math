import Theoretical.Transfer.Quantum.QuantumOracleBackendSequential
import Theoretical.Transfer.Quantum.QuantumOracleBackendResources

/-!
# Exact fair bit vectors from a finite Hadamard/measurement circuit

One qubit is reused: each computational-basis measurement leaves a basis state,
and applying H to either basis state gives the next unbiased measurement. Every
branch, including the zero branches of deterministic instructions, is counted.
The empty sampler is the empty code. No random kernel is executable input.
-/
set_option backward.isDefEq.respectTransparency false

namespace NuSeal.QuantumOracleBackend
open EncodedOracleDAG FiniteRealLaw
open scoped BigOperators

def oneQubitBasis (value : Bool) (z : ℂ) : Amplitude 0 :=
  fun b => if b 0 = value then z else 0

@[simp] theorem mass_oneQubitBasis (value : Bool) (z : ℂ) :
    mass (oneQubitBasis value z) = Complex.normSq z := by
  rw [mass, sum_register_split 0]
  cases value <;> simp [oneQubitBasis]

theorem zeroState_oneQubitBasis : zeroState 0 = oneQubitBasis false 1 := by
  funext b
  have hb : b = (fun _ => false) ↔ b 0 = false := by
    constructor
    · intro h; simp [h]
    · intro h
      funext i
      have hi : i = 0 := by omega
      simpa [hi] using h
  simp [zeroState, oneQubitBasis, hb]

noncomputable def hadamardCoefficient (old result : Bool) (z : ℂ) : ℂ :=
  if old && result then -(z / sqrtTwo) else z / sqrtTwo

theorem project_hadamard_oneQubitBasis (old result : Bool) (z : ℂ) :
    project 0 result (hadamard 0 (oneQubitBasis old z)) =
      oneQubitBasis result (hadamardCoefficient old result z) := by
  funext b
  cases old <;> cases result <;> cases hb : b 0 <;>
    simp [project, hadamard, oneQubitBasis, hadamardCoefficient, hb, neg_div]

@[simp] theorem normSq_hadamardCoefficient (old result : Bool) (z : ℂ) :
    Complex.normSq (hadamardCoefficient old result z) = Complex.normSq z / 2 := by
  cases old <;> cases result <;>
    simp [hadamardCoefficient]

namespace Code

/-- Write independent fair bits to the listed destinations, reusing one qubit. -/
def fairBitsAt {c : Nat} : (n : Nat) → (Fin n → Fin c) → Code c 0
  | 0, _ => .nil
  | n + 1, wire => .cons ⟨.always, .gate (.h 0)⟩
      (.cons ⟨.always, .measure 0 (wire 0)⟩
        (fairBitsAt n (fun i => wire i.succ)))

@[simp] theorem length_fairBitsAt {c : Nat} (n : Nat) (wire : Fin n → Fin c) :
    (fairBitsAt n wire).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fairBitsAt, length, ih]; omega

end Code

/-- Classical observation of the finite list of measurement destinations. -/
def writeMeasuredBits {c : Nat} : (n : Nat) → (Fin n → Fin c) → Bits c → Bits n → Bits c
  | 0, _, memory, _ => memory
  | n + 1, wire, memory, value => writeMeasuredBits n (fun i => wire i.succ)
      (Function.update memory (wire 0) (value 0)) (fun i => value i.succ)

theorem sum_bits_succ (n : Nat) (f : Bits (n + 1) → ℝ) :
    (∑ value, f value) = ∑ b : Bool, ∑ value : Bits n, f (Fin.cons b value) := by
  exact (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) f).symm.trans
    (Fintype.sum_prod_type _)

/-- The expectation of the actual complete trace sum, from any scaled basis state. -/
theorem Code.expectClassical_fairBitsAt {c : Nat} (n : Nat) (wire : Fin n → Fin c)
    (memory : Bits c) (old : Bool) (z : ℂ) (test : Bits c → ℝ) :
    (Code.fairBitsAt n wire).expectClassical ⟨memory, oneQubitBasis old z⟩ test =
      Complex.normSq z * (2 : ℝ)⁻¹ ^ n *
        ∑ value : Bits n, test (writeMeasuredBits n wire memory value) := by
  induction n generalizing memory old z with
  | zero => simp [Code.fairBitsAt, Code.expectClassical, writeMeasuredBits]
  | succ n ih =>
      rw [Code.fairBitsAt, Code.expectClassical, Code.expectOutput_cons,
        Fintype.sum_bool]
      have hz : (Code.cons (Instruction.mk Guard.always (Operation.measure 0 (wire 0)))
          (Code.fairBitsAt n (fun i => wire i.succ))).expectOutput
          (Instruction.branch (Instruction.mk Guard.always (Operation.gate (Gate.h 0)))
            ⟨memory, oneQubitBasis old z⟩ true) (fun s => test s.classical) = 0 := by
        apply Code.expectOutput_zero
        rfl
      rw [hz, zero_add]
      simp only [Instruction.branch, Guard.eval, Operation.branch, deterministicBranch,
        Bool.false_eq_true, ↓reduceIte, Gate.apply]
      rw [Code.expectOutput_cons]
      simp only [Instruction.branch, Guard.eval, ↓reduceIte, Operation.branch,
        project_hadamard_oneQubitBasis]
      change (∑ result : Bool, (Code.fairBitsAt n (fun i => wire i.succ)).expectClassical
        ⟨Function.update memory (wire 0) result,
          oneQubitBasis result (hadamardCoefficient old result z)⟩ test) = _
      simp only [ih, normSq_hadamardCoefficient]
      rw [sum_bits_succ]
      simp only [writeMeasuredBits, Fin.cons_zero, Fin.cons_succ]
      rw [← Finset.mul_sum, pow_succ]
      ring

theorem writeMeasuredBits_outside {c : Nat} (n : Nat) (wire : Fin n → Fin c)
    (memory : Bits c) (value : Bits n) (j : Fin c) (outside : ∀ i, j ≠ wire i) :
    writeMeasuredBits n wire memory value j = memory j := by
  induction n generalizing memory with
  | zero => rfl
  | succ n ih =>
      rw [writeMeasuredBits, ih]
      · exact Function.update_of_ne (outside 0) _ _
      · intro i; exact outside i.succ

theorem writeMeasuredBits_at {c : Nat} (n : Nat) (wire : Fin n → Fin c)
    (hinj : Function.Injective wire) (memory : Bits c) (value : Bits n) (i : Fin n) :
    writeMeasuredBits n wire memory value (wire i) = value i := by
  induction n generalizing memory with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [writeMeasuredBits, writeMeasuredBits_outside]
        · simp
        · intro k h
          have he := hinj h
          exact Fin.succ_ne_zero k he.symm
      · exact ih (fun k => wire k.succ)
          (fun a b h => Fin.succ_injective _ (hinj h)) _ _ _

theorem writeMeasuredBits_id (n : Nat) (memory value : Bits n) :
    writeMeasuredBits n (fun i => i) memory value = value := by
  funext i
  exact writeMeasuredBits_at n (fun i => i) (fun _ _ h => h) memory value i

/-- A concrete H/measurement implementation of an n-bit fair tape. -/
def fairBits (n : Nat) : Primitive 0 n where
  classicalPrivate := n
  quantumExtra := 0
  code := Code.fairBitsAt n (fun i => Fin.cast (Nat.zero_add n).symm i)
  output := fun i => Fin.cast (Nat.zero_add n).symm i

@[simp] theorem fairBits_classicalPrivate (n : Nat) :
    (fairBits n).classicalPrivate = n := rfl

@[simp] theorem fairBits_quantumExtra (n : Nat) :
    (fairBits n).quantumExtra = 0 := rfl

@[simp] theorem fairBits_code_length (n : Nat) :
    (fairBits n).code.length = 2 * n := Code.length_fairBitsAt _ _

/-- All classical output tests have exactly the uniform expectation. -/
theorem fairBits_law_expect (n : Nat) (input : Bits 0) (test : Bits n → ℝ) :
    ((fairBits n).law input).expect test = (uniform (Bits n)).expect test := by
  rw [Primitive.law_expectOutput]
  simp only [fairBits, Primitive.initial]
  rw [zeroState_oneQubitBasis]
  change (Code.fairBitsAt n (fun i => Fin.cast (Nat.zero_add n).symm i)).expectClassical
    ⟨Fin.append input (fun _ : Fin n => false), oneQubitBasis false 1⟩
    (fun memory => test (fun i => memory (Fin.cast (Nat.zero_add n).symm i))) = _
  rw [Code.expectClassical_fairBitsAt]
  have hwrite (value : Bits n) :
      (fun i => writeMeasuredBits n (fun j => Fin.cast (Nat.zero_add n).symm j)
        (Fin.append input (fun _ : Fin n => false)) value
        (Fin.cast (Nat.zero_add n).symm i)) = value := by
    funext i
    exact writeMeasuredBits_at n _ (Fin.cast_injective _) _ value i
  simp only [hwrite, Complex.normSq_one, one_mul]
  simp [expect, uniform, Fintype.card_fin, ← Finset.mul_sum,
    Nat.cast_pow, inv_pow]

/-- Exact equality of the derived Born law, without a supplied semantics field. -/
theorem fairBits_law (n : Nat) (input : Bits 0) :
    (fairBits n).law input = uniform (Bits n) :=
  eq_of_expect_eq _ _ (fairBits_law_expect n input)

/-- The named one-bit primitive uses two actual instructions. -/
def fairBit : Primitive 0 1 := fairBits 1

theorem fairBit_law (input : Bits 0) : fairBit.law input = uniform (Bits 1) :=
  fairBits_law 1 input

theorem fairBit_bool_law (input : Bits 0) :
    (fairBit.law input).map (fun value => value 0) = uniform Bool := by
  apply eq_of_expect_eq
  intro test
  rw [expect_map, fairBit_law]
  simp only [expect, uniform]
  rw [sum_bits_succ]
  simp

theorem Code.dataBits_fairBitsAt {c : Nat} (n : Nat) (wire : Fin n → Fin c) :
    dataBits (Code.fairBitsAt n wire).data = 1 + 14 * n + ∑ i, (wire i).val := by
  induction n with
  | zero => simp [Code.fairBitsAt, Code.data]
  | succ n ih =>
      simp only [Code.fairBitsAt, Code.data, Instruction.data, Guard.data,
        Operation.data, Gate.data, dataBits_cons, dataBits_append, dataBits_nil,
        ih, Fin.sum_univ_succ]
      omega

theorem twice_sum_fin_val (n : Nat) : (2 * ∑ i : Fin n, i.val) + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, zero_add]
      nlinarith

/-- Exact literal size includes operand encodings and the output wiring. -/
theorem fairBits_literal_length (n : Nat) :
    (fairBits n).literal.length = n * n + 16 * n + 5 := by
  have hs := twice_sum_fin_val n
  simp only [Primitive.literal, length_encodeData, Primitive.data, fairBits,
    dataBits_append, dataBits_cons, dataBits_nil, Code.dataBits_fairBitsAt,
    Fin.val_cast]
  simp only [dataBits, List.map_ofFn, List.sum_ofFn, Function.comp_def, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

theorem fairBits_circuitClock (n : Nat) :
    (fairBits n).circuitClock = 6 * n + 2 := by
  simp only [Primitive.circuitClock, fairBits_classicalPrivate, fairBits_quantumExtra,
    fairBits_code_length]
  omega

theorem fairBits_measuredResource (n : Nat) :
    (fairBits n).measuredResource = n * n + 24 * n + 8 := by
  simp only [Primitive.measuredResource, fairBits_classicalPrivate, fairBits_quantumExtra,
    fairBits_circuitClock, fairBits_literal_length]
  omega

/-- Any polynomially sized classical tape has a polynomial quantum implementation. -/
theorem fairBits_polynomialFamily (width : Nat → Nat)
    (hw : WrapperResources.PolynomiallyBounded width) :
    PolynomialFamily (fun N => fairBits (width N)) := by
  apply polynomialFamily_of_dimensions
  · exact WrapperResources.polynomiallyBounded_const 0
  · exact hw
  · exact hw
  · exact WrapperResources.polynomiallyBounded_const 0
  · simpa only [fairBits_code_length] using
      WrapperResources.polynomiallyBounded_mul
        (WrapperResources.polynomiallyBounded_const 2) hw

end NuSeal.QuantumOracleBackend

#print axioms NuSeal.QuantumOracleBackend.Code.expectClassical_fairBitsAt
#print axioms NuSeal.QuantumOracleBackend.fairBits_law
#print axioms NuSeal.QuantumOracleBackend.fairBit_bool_law
#print axioms NuSeal.QuantumOracleBackend.fairBits_literal_length
#print axioms NuSeal.QuantumOracleBackend.fairBits_measuredResource
#print axioms NuSeal.QuantumOracleBackend.fairBits_polynomialFamily
