import Theoretical.Source.FixedNormalizationWiring
import Theoretical.Circuits.FPNandPins

/-!
# An actual three-NAND circuit for the fixed-dimension source normalizer

Every output is a public-index choice of an input incidence bit, false, or
true. Three NAND gates generate both constants from an existing input. There
is no additional input bit and no data-dependent choice of output dimension.
The evaluation theorem refers to the original `normalizedExactCover` matrix.
-/
namespace NuSeal.Exploration.FixedNormalizationCircuit
open SourcePromise NandArithmetic

def boolInt (b : Bool) : Int := if b then 1 else 0

/-- Reuse input zero as the constant seed; all data inputs are retained. -/
def seedInput (n : Nat) (hn : 0 < n) : Fin (n + 1) → Fin n :=
  Fin.lastCases ⟨0, hn⟩ (fun i => i)

@[simp] theorem seedInput_data {n : Nat} (hn : 0 < n) (i : Fin n) :
    seedInput n hn i.castSucc = i := by simp [seedInput]

def tablePins (n : Nat) (hn : 0 < n) : Circuit n (n + 2) :=
  (FPNand.pins n).relabel (seedInput n hn)

@[simp] theorem tablePins_gates (n : Nat) (hn : 0 < n) :
    (tablePins n hn).gates = 3 := by simp [tablePins]

@[simp] theorem tablePins_data {n : Nat} (hn : 0 < n)
    (input : Fin n → Bool) (i : Fin n) :
    (tablePins n hn).eval input (i.castAdd 2) = input i := by
  simp [tablePins, Function.comp_def]

@[simp] theorem tablePins_false {n : Nat} (hn : 0 < n) (input : Fin n → Bool) :
    (tablePins n hn).eval input (Fin.natAdd n (0 : Fin 2)) = false := by
  simp [tablePins]

@[simp] theorem tablePins_true {n : Nat} (hn : 0 < n) (input : Fin n → Bool) :
    (tablePins n hn).eval input (Fin.natAdd n (1 : Fin 2)) = true := by
  simp [tablePins]

def inputMatrix {M J : Nat} (input : Fin (M * J) → Bool) : Fin M → Fin J → Int :=
  fun r c => boolInt (input (finProdFinEquiv (r, c)))

theorem inputMatrix_binary {M J : Nat} (input : Fin (M * J) → Bool) :
    BinaryMatrix (inputMatrix input) := by
  intro r c
  cases h : input (finProdFinEquiv (r, c)) <;> simp [inputMatrix, boolInt, h]

def inputWires (M J : Nat) : Fin M → Fin J → Fin (M * J + 2) :=
  fun r c => (finProdFinEquiv (r, c)).castAdd 2

def outputWires (M J K : Nat) (hK : 0 < K) (hM : 0 < M) :
    Fin (normalizationIndex M J K ^ 2) →
      Fin (normalizationIndex M J K ^ 2) → Fin (M * J + 2) :=
  FixedNormalizationWiring.normalize
    (Fin.natAdd (M * J) (0 : Fin 2)) (Fin.natAdd (M * J) (1 : Fin 2))
    (inputWires M J) K hK hM

/-- The actual NAND syntax. Output selection and input relabelling add no gates. -/
def circuit (M J K : Nat) (hM : 0 < M) (hK : 0 < K) (hKJ : K ≤ J) :
    Circuit (M * J) ((normalizationIndex M J K ^ 2) * (normalizationIndex M J K ^ 2)) :=
  (tablePins (M * J) (Nat.mul_pos hM (hK.trans_le hKJ))).mapOutput
    (fun i => let rc := finProdFinEquiv.symm i
      outputWires M J K hK hM rc.1 rc.2)

@[simp] theorem circuit_gates (M J K : Nat) (hM : 0 < M) (hK : 0 < K)
    (hKJ : K ≤ J) : (circuit M J K hM hK hKJ).gates = 3 := by
  simp [circuit]

/-- Exact evaluation, entry by entry, against the legacy integer normalizer. -/
theorem circuit_eval (M J K : Nat) (hM : 0 < M) (hK : 0 < K) (hKJ : K ≤ J)
    (input : Fin (M * J) → Bool)
    (r c : Fin (normalizationIndex M J K ^ 2)) :
    boolInt ((circuit M J K hM hK hKJ).eval input (finProdFinEquiv (r, c))) =
      normalizedExactCover (inputMatrix input) K hK hM r c := by
  let hn : 0 < M * J := Nat.mul_pos hM (hK.trans_le hKJ)
  let eval : Fin (M * J + 2) → Int := fun w => boolInt ((tablePins (M * J) hn).eval input w)
  have hz : eval (Fin.natAdd (M * J) (0 : Fin 2)) = 0 := by simp [eval, boolInt]
  have ho : eval (Fin.natAdd (M * J) (1 : Fin 2)) = 1 := by simp [eval, boolInt]
  have h := FixedNormalizationWiring.eval_normalize eval
    (Fin.natAdd (M * J) (0 : Fin 2)) (Fin.natAdd (M * J) (1 : Fin 2))
    hz ho (inputWires M J) K hK hM
  have hinput : (fun r c => eval (inputWires M J r c)) = inputMatrix input := by
    funext r c
    simp [eval, inputWires, inputMatrix]
  rw [hinput] at h
  simpa only [circuit, Circuit.eval_mapOutput, Function.comp_apply,
    Equiv.symm_apply_apply, outputWires, eval]
    using congrFun (congrFun h r) c

/-- Fixed dimensions need no small-instance branch. K≤J still gives a polynomial
index bound when the real copies-and-singletons normalizer is used directly. -/
theorem index_lt_polynomial (M J K : Nat) (hK : 0 < K) (hKJ : K ≤ J) :
    normalizationIndex M J K < 32 * (M + J + 1) * J := by
  have ht : 0 < normalizationCopies M J := by unfold normalizationCopies; omega
  have hk : 0 < normalizationWeight M J K := Nat.mul_pos ht hK
  have h := pow_clog_lt_twice (16 * normalizationWeight M J K) (by omega)
  have hindex : normalizationIndex M J K < 32 * normalizationWeight M J K := by
    change 2 ^ Nat.clog 2 (16 * normalizationWeight M J K) < _
    omega
  have hmul := Nat.mul_le_mul_left (32 * (M + J + 1)) hKJ
  unfold normalizationWeight normalizationCopies at hindex
  nlinarith

theorem outputLength_le_polynomial (M J K : Nat) (hK : 0 < K) (hKJ : K ≤ J) :
    (normalizationIndex M J K ^ 2) * (normalizationIndex M J K ^ 2) ≤
      (32 * (M + J + 1) * J) ^ 4 := by
  have h := Nat.pow_le_pow_left (Nat.le_of_lt (index_lt_polynomial M J K hK hKJ)) 4
  nlinarith

end NuSeal.Exploration.FixedNormalizationCircuit
