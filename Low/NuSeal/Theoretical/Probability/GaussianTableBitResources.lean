import Theoretical.Encryption.InnerMatrixSchemeNoise
import Theoretical.Circuits.NandMachineFamilyResourcesGenerated

/-!
# Bit sizes of the original finite Gaussian table

These bounds concern the exact Taylor/nearest-rounding table, not an ideal
Gaussian. They bound fixed compiled data and sample tapes. They do not yet
assert a runtime for uniform rational table generation or table selection.
-/
namespace NuSeal.GaussianTableBitResources
open InnerMatrixScheme WrapperResources NandMachineFamilyResources
open scoped BigOperators

theorem expPartial_one_le (terms : Nat) {x : ℚ} (hx : 0 ≤ x) :
    1 ≤ expPartial terms x := by
  have h := Finset.single_le_sum (f := fun i : Nat => x ^ i / (i.factorial : ℚ))
    (s := Finset.range (terms + 1)) (a := 0) (fun i _ => by positivity) (by simp)
  simpa [expPartial] using h

theorem tableWeight_le (c : Config) (j : Fin c.tableEntries) :
    tableWeight c j ≤ 2 ^ c.tablePrecision := by
  have he : 1 ≤ expPartial c.tableTerms
      ((tableInteger c j : ℚ)^2 / (2 * (c.n : ℚ)^2)) :=
    expPartial_one_le _ (by positivity)
  have hq : (2 : ℚ)^c.tablePrecision /
      expPartial c.tableTerms ((tableInteger c j : ℚ)^2 / (2 * (c.n : ℚ)^2)) ≤
      2^c.tablePrecision := div_le_self (by positivity) he
  have hf := Nat.floor_mono (add_le_add_right hq (1 / 2 : ℚ))
  have hround : nearestTiesUp ((2 : ℚ)^c.tablePrecision) = 2^c.tablePrecision := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using nearestTiesUp_nat (2^c.tablePrecision)
  have hf' : tableWeight c j ≤ nearestTiesUp ((2 : ℚ)^c.tablePrecision) := by
    simpa only [tableWeight, nearestTiesUp, add_comm] using hf
  rw [hround] at hf'
  exact hf'

theorem tableTotal_le (c : Config) :
    tableTotal c ≤ c.tableEntries * 2 ^ c.tablePrecision := by
  unfold tableTotal tableList
  rw [List.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin c.tableEntries, 2 ^ c.tablePrecision :=
      Finset.sum_le_sum (fun j _ => tableWeight_le c j)
    _ = _ := by simp

theorem tableTotal_le_pow (c : Config) :
    tableTotal c ≤ 2 ^ (c.tablePrecision + c.tableEntries) := by
  have h : c.tableEntries ≤ 2 ^ c.tableEntries := Nat.le_of_lt (Nat.lt_two_pow_self)
  calc
    _ ≤ c.tableEntries * 2 ^ c.tablePrecision := tableTotal_le c
    _ ≤ 2 ^ c.tableEntries * 2 ^ c.tablePrecision := Nat.mul_le_mul_right _ h
    _ = _ := by rw [← pow_add, Nat.add_comm]

theorem tableTotal_bitLength_le (c : Config) :
    (tableTotal c).log2 + 1 ≤ c.tablePrecision + c.tableEntries + 1 := by
  rw [Nat.log2_eq_log_two]
  have h := Nat.log_mono_right (b := 2) (tableTotal_le_pow c)
  simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.add_le_add_right h 1

theorem tablePrecision_le (c : Config) :
    c.tablePrecision ≤ 8 * c.n + 8 * c.tableEntries := by
  unfold Config.tablePrecision
  exact Nat.add_le_add_left (clog_two_le_self _) _

theorem noiseWidth_le (c : Config) :
    c.noiseWidth ≤ 18 * c.n^2 + 16 * c.n + 10 := by
  have hb := tableTotal_bitLength_le c
  have hp := tablePrecision_le c
  unfold Config.noiseWidth
  unfold Config.tableEntries at hb hp
  omega

/-- Even an uncompressed fixed-width table has polynomial total bit length. -/
def tableBitBudget (c : Config) : Nat :=
  c.tableEntries * (c.tablePrecision + c.tableEntries + 1)

theorem tableBitBudget_le (c : Config) :
    tableBitBudget c ≤ (2 * c.n^2 + 1) * (18 * c.n^2 + 8 * c.n + 10) := by
  have hp := tablePrecision_le c
  unfold tableBitBudget
  apply Nat.mul_le_mul_left
  unfold Config.tableEntries at hp ⊢
  omega

theorem noiseWidth_polynomiallyBounded (c : Nat → Config)
    (hn : PolynomiallyBounded (fun N => (c N).n)) :
    PolynomiallyBounded (fun N => (c N).noiseWidth) := by
  apply polynomiallyBounded_of_le (g := fun N => 18*(c N).n^2+16*(c N).n+10)
  · repeat first
      | assumption
      | exact polynomiallyBounded_const _
      | exact polynomiallyBounded_pow hn 2
      | apply polynomiallyBounded_add
      | apply polynomiallyBounded_mul
  · exact fun N => noiseWidth_le (c N)

theorem tableBitBudget_polynomiallyBounded (c : Nat → Config)
    (hn : PolynomiallyBounded (fun N => (c N).n)) :
    PolynomiallyBounded (fun N => tableBitBudget (c N)) := by
  apply polynomiallyBounded_of_le (g := fun N =>
    (2*(c N).n^2+1)*(18*(c N).n^2+8*(c N).n+10))
  · repeat first
      | assumption
      | exact polynomiallyBounded_const _
      | exact polynomiallyBounded_pow hn 2
      | apply polynomiallyBounded_add
      | apply polynomiallyBounded_mul
  · exact fun N => tableBitBudget_le (c N)

end NuSeal.GaussianTableBitResources
