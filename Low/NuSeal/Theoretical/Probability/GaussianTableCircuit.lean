import Theoretical.Probability.GaussianTableCircuitThresholds
import Theoretical.Probability.ModuloSamplerTM2

/-! # NAND comparisons and counting for the actual cumulative table scan -/
namespace NuSeal.GaussianTableCircuit
open InnerMatrixScheme NandArithmetic
open scoped BigOperators

theorem countLE_eq_sum (xs : List Nat) (r : Nat) :
    countLE xs r = ∑ j : Fin xs.length, if xs.get j ≤ r then 1 else 0 := by
  induction xs with
  | nil => simp [countLE]
  | cons a xs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, countLE]
    exact congrArg (fun z => (if a ≤ r then 1 else 0) + z) ih

def threshold (entries : List Nat) (j : Fin entries.length) : Nat :=
  (thresholds entries).get (j.cast (thresholds_length entries).symm)

theorem tableSelect_eq_sum (entries : List Nat) (r : Nat) :
    tableSelect entries r = ∑ j : Fin entries.length, if threshold entries j ≤ r then 1 else 0 := by
  rw [tableSelect_eq_countLE, countLE_eq_sum]
  exact Fintype.sum_equiv (finCongr (thresholds_length entries)) _ _ (by intro i; rfl)

def selectCircuit {m w : Nat} (zero one : Fin m) (entries : List Nat)
    (rank : Circuit m w) : Circuit m entries.length :=
  CompilerTagCircuit.countCircuit zero (fun j =>
    Circuit.checkLE one (Circuit.constWord one w (threshold entries j)) rank)

theorem selectCircuit_value {m w : Nat} (zero one : Fin m) (entries : List Nat)
    (rank : Circuit m w) (x : Fin m → Bool) (hz : x zero = false) (ho : x one = true)
    (hfit : entries.sum < 2 ^ w) :
    wordValue ((selectCircuit zero one entries rank).eval x) =
      tableSelect entries (wordValue (rank.eval x)) := by
  rw [selectCircuit, CompilerTagCircuit.countCircuit_value zero _ x hz, tableSelect_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  have ht : threshold entries j < 2 ^ w :=
    (thresholds_le_sum entries _ (List.get_mem _ _)).trans_lt hfit
  have he := Circuit.eval_checkLE one (Circuit.constWord one w (threshold entries j)) rank x ho
  rw [Circuit.constWord_value one w _ x ho ht] at he
  by_cases h : threshold entries j ≤ wordValue (rank.eval x)
  · simp only [ite_eq_left h, he.mpr h, bitValue, ite_true]
  · have hh : (Circuit.checkLE one (Circuit.constWord one w (threshold entries j)) rank).eval x 0 = false :=
      Bool.eq_false_iff.mpr (fun hb => h (he.mp hb))
    simp only [ite_eq_right h, hh, bitValue, Bool.false_eq_true, ite_false]

@[simp] theorem selectCircuit_gates {m w : Nat} (zero one : Fin m) (entries : List Nat)
    (rank : Circuit m w) :
    (selectCircuit zero one entries rank).gates =
      entries.length * (1 + rank.gates + 20*w) + 19 * (entries.length * (entries.length-1) / 2) := by
  simp only [selectCircuit, CompilerTagCircuit.countCircuit_gates, Circuit.gates_checkLE,
    Circuit.gates_constWord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Share the modulo stage once, then compare its wires to every cumulative threshold. -/
def samplerCircuit {n : Nat} (seed : Fin n) (w : Nat) (entries : List Nat) :
    Circuit n entries.length :=
  ((ModuloSamplerTM2.moduloCircuit seed w entries.sum).fanout
    (KESelectorCircuit.constants seed)).comp
    (selectCircuit (KESelectorCircuit.zero w) (KESelectorCircuit.one w) entries
      (Circuit.select (fun i : Fin w => i.castAdd 2)))

theorem samplerCircuit_value {n : Nat} (seed : Fin n) (w : Nat) (entries : List Nat)
    (hpos : 0 < entries.sum) (hfit : entries.sum < 2 ^ w) (bits : Fin n → Bool) :
    wordValue ((samplerCircuit seed w entries).eval bits) =
      tableSelect entries (bitsNat bits % entries.sum) := by
  let y := (ModuloSamplerTM2.moduloCircuit seed w entries.sum).eval bits
  have he : Fin.append y ((KESelectorCircuit.constants seed).eval bits) =
      KESelectorCircuit.pinned y := by rw [KESelectorCircuit.constants_eval]; rfl
  rw [samplerCircuit, Circuit.eval_comp, Circuit.eval_fanout, he]
  rw [selectCircuit_value _ _ _ _ _ (KESelectorCircuit.pinned_zero y)
    (KESelectorCircuit.pinned_one y) hfit]
  have hr : (Circuit.select (fun i : Fin w => i.castAdd 2)).eval
      (KESelectorCircuit.pinned y) = y := by funext i; simp
  rw [hr, ModuloSamplerTM2.moduloCircuit_value seed w _ hpos hfit.le]

@[simp] theorem samplerCircuit_gates {n : Nat} (seed : Fin n) (w : Nat) (entries : List Nat) :
    (samplerCircuit seed w entries).gates =
      ModuloSamplerTM2.gateBudget n w + 3 + entries.length*(1+20*w) +
        19*(entries.length*(entries.length-1)/2) := by
  simp [samplerCircuit]
  omega

end NuSeal.GaussianTableCircuit
