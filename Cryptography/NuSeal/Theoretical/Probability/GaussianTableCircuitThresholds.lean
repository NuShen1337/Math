import Theoretical.Encryption.InnerMatrixSchemeNoise
import Theoretical.Compiler.CompilerTagCircuit

/-! # Exact cumulative-table thresholds, including zero-weight entries -/
namespace NuSeal.GaussianTableCircuit
open InnerMatrixScheme NandArithmetic

/-- Inclusive cumulative weights, retaining zero entries. -/
def thresholds : List Nat → List Nat
  | [] => []
  | a :: rest => a :: (thresholds rest).map (a + ·)

def countLE : List Nat → Nat → Nat
  | [], _ => 0
  | a :: rest, r => (if a ≤ r then 1 else 0) + countLE rest r

@[simp] theorem thresholds_length (entries : List Nat) :
    (thresholds entries).length = entries.length := by
  induction entries <;> simp [thresholds, *]

theorem countLE_map_add (xs : List Nat) (a r : Nat) (ha : a ≤ r) :
    countLE (xs.map (a + ·)) r = countLE xs (r - a) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.map_cons, countLE, ih]
    congr 1
    exact if_congr (by omega) rfl rfl

theorem countLE_map_add_zero (xs : List Nat) (a r : Nat) (ha : r < a) :
    countLE (xs.map (a + ·)) r = 0 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [List.map_cons, countLE, ite_eq_right (by omega : ¬ a+b ≤ r), ih, zero_add]

/-- The original subtracting scan equals counting crossed cumulative boundaries.
Valid ranks and zero-weight entries need no separate side condition. -/
theorem tableSelect_eq_countLE (entries : List Nat) (r : Nat) :
    tableSelect entries r = countLE (thresholds entries) r := by
  induction entries generalizing r with
  | nil => rfl
  | cons a rest ih =>
    rw [thresholds, countLE]
    by_cases h : r < a
    · rw [ite_eq_right (by omega : ¬a ≤ r), countLE_map_add_zero _ _ _ h]
      simp [tableSelect, h]
    · rw [ite_eq_left (by omega : a ≤ r), countLE_map_add _ _ _ (by omega)]
      simp [tableSelect, h, ih]

theorem thresholds_le_sum (entries : List Nat) (a : Nat) (ha : a ∈ thresholds entries) :
    a ≤ entries.sum := by
  induction entries generalizing a with
  | nil => simp [thresholds] at ha
  | cons b rest ih =>
    simp only [thresholds, List.mem_cons, List.mem_map] at ha
    rcases ha with rfl | ⟨v,hv,rfl⟩
    · simp
    · simp only [List.sum_cons]
      exact Nat.add_le_add_left (ih v hv) b

end NuSeal.GaussianTableCircuit
