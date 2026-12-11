import Theoretical.Probability.GaussianTableApproxTail

/-! # Infinite discrete Gaussian and the exact finite cutoff

Every integer remains in the comparison law. The finite table is embedded by
zero extension, so no conditioning is hidden in the final distance.
-/
namespace NuSeal.InnerMatrixScheme
open scoped BigOperators
open FiniteRealLaw

theorem tableInteger_injective (c : Config) : Function.Injective (tableInteger c) := by
  intro a b hab
  apply Fin.ext
  unfold tableInteger at hab
  omega

theorem tableInteger_range (c : Config) (z : Int) :
    (∃ j, tableInteger c j = z) ↔ -((c.n ^ 2 : Nat) : Int) ≤ z ∧
      z ≤ ((c.n ^ 2 : Nat) : Int) := by
  constructor
  · rintro ⟨j, rfl⟩
    exact tableInteger_bounds c j
  · intro hz
    let j : Fin c.tableEntries := ⟨(z + ((c.n ^ 2 : Nat) : Int)).toNat, by
      unfold Config.tableEntries
      omega⟩
    refine ⟨j, ?_⟩
    dsimp [tableInteger, j]
    simp only [Nat.cast_pow] at hz ⊢
    omega

noncomputable def tableExtend (c : Config) (f : Fin c.tableEntries → ℝ) : Int → ℝ :=
  Function.extend (tableInteger c) f 0

@[simp] theorem tableExtend_at (c : Config) (f : Fin c.tableEntries → ℝ)
    (j : Fin c.tableEntries) : tableExtend c f (tableInteger c j) = f j :=
  (tableInteger_injective c).extend_apply _ _ _

theorem tableExtend_outside (c : Config) (f : Fin c.tableEntries → ℝ) (z : Int)
    (hz : ¬∃ j, tableInteger c j = z) : tableExtend c f z = 0 :=
  Function.extend_apply' _ _ _ hz

theorem tableExtend_nonneg (c : Config) (f : Fin c.tableEntries → ℝ)
    (hf : ∀ j, 0 ≤ f j) (z : Int) : 0 ≤ tableExtend c f z := by
  classical
  by_cases hz : ∃ j, tableInteger c j = z
  · obtain ⟨j, rfl⟩ := hz
    simpa using hf j
  · rw [tableExtend_outside c f z hz]

theorem tableExtend_summable (c : Config) (f : Fin c.tableEntries → ℝ) :
    Summable (tableExtend c f) :=
  (summable_extend_zero (tableInteger_injective c)).mpr (hasSum_fintype f).summable

theorem tableExtend_tsum (c : Config) (f : Fin c.tableEntries → ℝ) :
    (∑' z : Int, tableExtend c f z) = ∑ j, f j := by
  rw [tableExtend, tsum_extend_zero (tableInteger_injective c), tsum_fintype]

theorem tableExtend_div (c : Config) (f : Fin c.tableEntries → ℝ) (d : ℝ) (z : Int) :
    tableExtend c (fun j => f j / d) z = tableExtend c f z / d := by
  by_cases hz : ∃ j, tableInteger c j = z
  · obtain ⟨j, rfl⟩ := hz
    simp
  · rw [tableExtend_outside _ _ _ hz, tableExtend_outside _ _ _ hz, zero_div]

theorem tableExtend_abs_sub (c : Config) (f g : Fin c.tableEntries → ℝ) (z : Int) :
    |tableExtend c f z - tableExtend c g z| = tableExtend c (fun j => |f j - g j|) z := by
  by_cases hz : ∃ j, tableInteger c j = z
  · obtain ⟨j, rfl⟩ := hz
    simp
  · rw [tableExtend_outside _ _ _ hz, tableExtend_outside _ _ _ hz,
      tableExtend_outside _ _ _ hz]
    simp

noncomputable def gaussianOutsideWeight (n : Nat) (z : Int) : ℝ :=
  if -((n ^ 2 : Nat) : Int) ≤ z ∧ z ≤ ((n ^ 2 : Nat) : Int) then 0 else gaussianWeight n z

theorem gaussianOutsideWeight_nonneg (n : Nat) (z : Int) :
    0 ≤ gaussianOutsideWeight n z := by
  unfold gaussianOutsideWeight
  split_ifs
  · exact le_rfl
  · exact (gaussianWeight_pos _ _).le

theorem gaussianOutsideWeight_le (n : Nat) (z : Int) :
    gaussianOutsideWeight n z ≤ gaussianWeight n z := by
  unfold gaussianOutsideWeight
  split_ifs
  · exact (gaussianWeight_pos _ _).le
  · exact le_rfl

@[simp] theorem gaussianOutsideWeight_neg (n : Nat) (z : Int) :
    gaussianOutsideWeight n (-z) = gaussianOutsideWeight n z := by
  have h : (-((n ^ 2 : Nat) : Int) ≤ -z ∧ -z ≤ ((n ^ 2 : Nat) : Int)) ↔
      (-((n ^ 2 : Nat) : Int) ≤ z ∧ z ≤ ((n ^ 2 : Nat) : Int)) := by omega
  unfold gaussianOutsideWeight
  simp only [h, gaussianWeight_neg]

@[simp] theorem gaussianOutsideWeight_zero (n : Nat) : gaussianOutsideWeight n 0 = 0 := by
  simp [gaussianOutsideWeight]

theorem gaussianOutsideWeight_summable (n : Nat) (hn : 0 < n) :
    Summable (gaussianOutsideWeight n) :=
  Summable.of_nonneg_of_le (gaussianOutsideWeight_nonneg n)
    (gaussianOutsideWeight_le n) (gaussianWeight_int_summable n hn)

theorem gaussianOutsideWeight_nat_summable (n : Nat) (hn : 0 < n) :
    Summable (fun s : Nat => gaussianOutsideWeight n (s : Int)) :=
  Summable.of_nonneg_of_le (fun s => gaussianOutsideWeight_nonneg n (s : Int))
    (fun s => gaussianOutsideWeight_le n (s : Int)) (gaussianWeight_nat_summable n hn)

theorem gaussianOutsideWeight_nat_tsum (n : Nat) (hn : 0 < n) :
    (∑' s : Nat, gaussianOutsideWeight n (s : Int)) =
      ∑' s : Nat, gaussianWeight n ((n ^ 2 + (s + 1) : Nat) : Int) := by
  have he := (gaussianOutsideWeight_nat_summable n hn).sum_add_tsum_nat_add (n ^ 2 + 1)
  have hzero : (∑ s ∈ Finset.range (n ^ 2 + 1), gaussianOutsideWeight n (s : Int)) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    have hs' := Finset.mem_range.mp hs
    unfold gaussianOutsideWeight
    rw [ite_eq_left (by omega)]
  rw [hzero, zero_add] at he
  rw [← he]
  apply tsum_congr
  intro s
  unfold gaussianOutsideWeight
  rw [ite_eq_right (by omega)]
  congr 2
  omega

theorem gaussianOutsideWeight_tsum (n : Nat) (hn : 0 < n) :
    (∑' z : Int, gaussianOutsideWeight n z) = gaussianTail n := by
  have hs := gaussianOutsideWeight_nat_summable n hn
  have hs1 := (summable_nat_add_iff 1).mpr hs
  have hsneg : Summable (fun s : Nat => gaussianOutsideWeight n (-(s + 1))) := by
    simp_rw [gaussianOutsideWeight_neg]
    simpa only [Nat.cast_add, Nat.cast_one] using hs1
  rw [tsum_of_nat_of_neg_add_one hs hsneg]
  simp_rw [gaussianOutsideWeight_neg]
  have he := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_zero, gaussianOutsideWeight_zero, zero_add] at he
  have he' : (∑' s : Nat, gaussianOutsideWeight n ((s : Int) + 1)) =
      ∑' s : Nat, gaussianOutsideWeight n (s : Int) := by
    simpa only [Nat.cast_add, Nat.cast_one] using he
  rw [he', gaussianOutsideWeight_nat_tsum n hn]
  unfold gaussianTail
  ring

theorem gaussianWeight_split (c : Config) (z : Int) : gaussianWeight c.n z =
    tableExtend c (idealTableWeight c) z + gaussianOutsideWeight c.n z := by
  classical
  by_cases hz : ∃ j, tableInteger c j = z
  · have hin := (tableInteger_range c z).mp hz
    obtain ⟨j, rfl⟩ := hz
    rw [tableExtend_at, gaussianOutsideWeight, ite_eq_left hin, add_zero]
    rfl
  · have hout := fun h => hz ((tableInteger_range c z).mpr h)
    rw [tableExtend_outside _ _ _ hz, gaussianOutsideWeight, ite_eq_right hout, zero_add]

noncomputable def gaussianTotal (n : Nat) : ℝ := ∑' z : Int, gaussianWeight n z

theorem gaussianTotal_one_le_nat (n : Nat) (hn : 0 < n) : 1 ≤ gaussianTotal n := by
  have h := (gaussianWeight_int_summable n hn).sum_le_tsum {0}
    (fun z _ => (gaussianWeight_pos n z).le)
  simpa only [Finset.sum_singleton, gaussianWeight_zero, gaussianTotal] using h

theorem gaussianTotal_pos (n : Nat) (hn : 0 < n) : 0 < gaussianTotal n :=
  lt_of_lt_of_le zero_lt_one (gaussianTotal_one_le_nat n hn)

theorem gaussianTotal_split (c : Config) (hn : 0 < c.n) :
    gaussianTotal c.n = (∑ j, idealTableWeight c j) + gaussianTail c.n := by
  unfold gaussianTotal
  simp_rw [gaussianWeight_split c]
  rw [Summable.tsum_add (tableExtend_summable c _) (gaussianOutsideWeight_summable c.n hn),
    tableExtend_tsum, gaussianOutsideWeight_tsum c.n hn]

theorem gaussianTotal_one_le (c : Config) (hn : 0 < c.n) : 1 ≤ gaussianTotal c.n := by
  rw [gaussianTotal_split c hn]
  linarith [idealTableWeight_sum_one_le c, gaussianTail_nonneg c.n]

/-- Exact normalized infinite discrete Gaussian with weights proportional to
`exp(-j²/(2n²))`. -/
noncomputable def idealGaussianWeight (n : Nat) (z : Int) : ℝ :=
  gaussianWeight n z / gaussianTotal n

theorem idealGaussianWeight_summable (n : Nat) (hn : 0 < n) :
    Summable (idealGaussianWeight n) := (gaussianWeight_int_summable n hn).div_const _

theorem idealGaussianWeight_total (c : Config) (hn : 0 < c.n) :
    (∑' z : Int, idealGaussianWeight c.n z) = 1 := by
  simp only [idealGaussianWeight, tsum_div_const]
  exact div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (gaussianTotal_one_le c hn)))

theorem idealGaussianWeight_total_nat (n : Nat) (hn : 0 < n) :
    (∑' z : Int, idealGaussianWeight n z) = 1 := by
  simp only [idealGaussianWeight, tsum_div_const]
  exact div_self (ne_of_gt (gaussianTotal_pos n hn))

theorem idealGaussianWeight_nonneg (n : Nat) (hn : 0 < n) (z : Int) :
    0 ≤ idealGaussianWeight n z :=
  div_nonneg (gaussianWeight_pos n z).le (gaussianTotal_pos n hn).le

end NuSeal.InnerMatrixScheme
