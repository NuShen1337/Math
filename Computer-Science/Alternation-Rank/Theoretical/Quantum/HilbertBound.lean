import Theoretical.Quantum.HilbertBoundModel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace NPOracle

namespace HilbertBound

theorem weight_pos (a : Nat) : 0 < weight a := by unfold weight; positivity

private theorem prefix_step (b : Nat) :
    weight b ≤ 2 * (Real.sqrt ((b : ℝ) + 1) - Real.sqrt (b : ℝ)) := by
  let x := Real.sqrt (b : ℝ)
  let y := Real.sqrt ((b : ℝ) + 1)
  have hy : 0 < y := by dsimp only [y]; positivity
  have hxy : x ≤ y := Real.sqrt_le_sqrt (by linarith)
  have hx₂ : x ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hy₂ : y ^ 2 = (b : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have he : (y + x) * (y - x) = 1 := by nlinarith only [hx₂, hy₂]
  change 1 / y ≤ _
  apply (div_le_iff₀ hy).mpr
  have hle := mul_le_mul_of_nonneg_right (show y + x ≤ 2 * y by linarith only [hxy]) (sub_nonneg.mpr hxy)
  nlinarith only [he, hle]

private theorem prefix_weights (n : Nat) : ∑ b ∈ Finset.range n, weight b ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith only [ih, prefix_step n]

private theorem tail_step (b : Nat) :
    entry 0 (b + 1) * weight (b + 1) ≤ 2 * (weight b - weight (b + 1)) := by
  let x := Real.sqrt ((b : ℝ) + 1)
  let y := Real.sqrt (((b + 1 : Nat) : ℝ) + 1)
  have hx : 0 < x := by dsimp only [x]; positivity
  have hy : 0 < y := by dsimp only [y]; positivity
  have hxy : x ≤ y := Real.sqrt_le_sqrt (by push_cast; linarith)
  have hx₂ : x ^ 2 = (b : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hy₂ : y ^ 2 = (b : ℝ) + 1 + 1 := by
    dsimp only [y]
    rw [Nat.cast_succ]
    exact Real.sq_sqrt (by positivity)
  have he : (y - x) * (y + x) = 1 := by nlinarith only [hx₂, hy₂]
  have hp : 2 * (1 / x - 1 / y) = 2 / (x * y * (y + x)) := by
    field_simp
    nlinarith only [he]
  have hf : entry 0 (b + 1) = 1 / y ^ 2 := by
    simp only [entry, Nat.cast_zero, zero_add, Nat.cast_succ, hy₂]
  rw [hf]
  change (1 / y ^ 2) * (1 / y) ≤ 2 * (1 / x - 1 / y)
  rw [hp, div_mul_div_comm, one_mul]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simp only [one_mul]
  have hsum : y + x ≤ 2 * y := by linarith only [hxy]
  have hm := mul_le_mul hxy hsum (by positivity : 0 ≤ y + x) hy.le
  have hm := mul_le_mul_of_nonneg_right hm hy.le
  nlinarith only [hm]

private theorem tail_weights (a n : Nat) :
    ∑ j ∈ Finset.range n, entry 0 (a + 1 + j) * weight (a + 1 + j) ≤
      2 * (weight a - weight (a + n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show a + 1 + n = a + n + 1 by omega, ← Nat.add_assoc]
    linarith only [ih, tail_step (a + n)]

/-- Finite Hilbert row bound. The elementary split at a+1 gives constant
four, which also implies the π+1 constant used in UQ7. -/
theorem row_weight_bound (a n : Nat) :
    ∑ b ∈ Finset.range n, entry a b * weight b ≤ 4 * weight a := by
  have hprefix : ∑ b ∈ Finset.range (a + 1), entry a b * weight b ≤ 2 * weight a := by
    calc
      _ ≤ ∑ b ∈ Finset.range (a + 1), (1 / ((a : ℝ) + 1)) * weight b := by
        apply Finset.sum_le_sum
        intro b _
        apply mul_le_mul_of_nonneg_right _ (weight_pos b).le
        apply one_div_le_one_div_of_le (by positivity)
        have hb : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
        linarith only [hb]
      _ ≤ (1 / ((a : ℝ) + 1)) * (2 * Real.sqrt ((a : ℝ) + 1)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_succ] using prefix_weights (a + 1))
          (by positivity)
      _ = _ := by
        let y := Real.sqrt ((a : ℝ) + 1)
        have hy : 0 < y := by dsimp only [y]; positivity
        have he : y ^ 2 = (a : ℝ) + 1 := Real.sq_sqrt (by positivity)
        change (1 / ((a : ℝ) + 1)) * (2 * y) = 2 * (1 / y)
        rw [← he]
        field_simp
  by_cases hn : n ≤ a + 1
  · have hsubset := Finset.range_mono hn
    have hmono := Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (f := fun b => entry a b * weight b) (fun b _ _ => by unfold entry weight; positivity)
    linarith only [hmono.trans hprefix, (weight_pos a).le]
  · let tail := n - (a + 1)
    have he : n = a + 1 + tail := by dsimp only [tail]; omega
    rw [he, Finset.sum_range_add]
    have htail : (∑ b ∈ Finset.range tail, entry a (a + 1 + b) * weight (a + 1 + b)) ≤
        2 * (weight a - weight (a + tail)) := by
      apply le_trans _ (tail_weights a tail)
      apply Finset.sum_le_sum
      intro b _
      apply mul_le_mul_of_nonneg_right _ (weight_pos _).le
      unfold entry
      apply one_div_le_one_div_of_le (by positivity)
      rw [Nat.cast_zero, zero_add]
      linarith only [Nat.cast_nonneg (α := ℝ) a]
    linarith only [hprefix, htail, (weight_pos (a + tail)).le]

theorem hilbert_schur_weight_sum (a n : Nat) :
    ∑ b ∈ Finset.range n, entry a b * weight b ≤ (Real.pi + 1) * weight a :=
  (row_weight_bound a n).trans
    (mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_three]) (weight_pos a).le)

/-- Schur's estimate for a finite cross-cut block and its transpose. The
bound applies with any entries removed and to any dominated nonnegative block. -/
theorem cross_cut_quadratic (m n : Nat) (block : Nat → Nat → ℝ)
    (hblock : ∀ i < m, ∀ j < n, 0 ≤ block i j ∧ block i j ≤ entry i j)
    (x y : Nat → ℝ) :
    2 * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, block i j * x i * y j) ≤
      (Real.pi + 1) * ((∑ i ∈ Finset.range m, x i ^ 2) + ∑ j ∈ Finset.range n, y j ^ 2) := by
  let u (i : Nat) := x i ^ 2 / weight i
  let v (j : Nat) := y j ^ 2 / weight j
  have hsingle (i j : Nat) (hi : i < m) (hj : j < n) :
      2 * (block i j * x i * y j) ≤ u i * (entry i j * weight j) + v j * (entry i j * weight i) := by
    have ha := (hblock i hi j hj).1
    have hab := (hblock i hi j hj).2
    have hamgm : 2 * (x i * y j) ≤ u i * weight j + v j * weight i := by
      calc
        _ ≤ (x i ^ 2 * weight j ^ 2 + y j ^ 2 * weight i ^ 2) / (weight i * weight j) :=
          (le_div_iff₀ (mul_pos (weight_pos i) (weight_pos j))).2
            (by nlinarith only [sq_nonneg (x i * weight j - y j * weight i)])
        _ = _ := by
          dsimp only [u, v]
          field_simp [(weight_pos i).ne', (weight_pos j).ne']
    calc
      _ = (2 * (x i * y j)) * block i j := by ring
      _ ≤ _ * (u i * weight j + v j * weight i) := by
        exact mul_le_mul_of_nonneg_right hamgm ha |>.trans_eq (mul_comm _ _)
      _ ≤ entry i j * (u i * weight j + v j * weight i) := by
        apply mul_le_mul_of_nonneg_right hab
        exact add_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (weight_pos i).le) (weight_pos j).le)
          (mul_nonneg (div_nonneg (sq_nonneg _) (weight_pos j).le) (weight_pos i).le)
      _ = _ := by ring
  have hsym (i j : Nat) : entry i j = entry j i := by unfold entry; congr 1; ring
  calc
    _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        (u i * (entry i j * weight j) + v j * (entry i j * weight i)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        hsingle i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    _ = (∑ i ∈ Finset.range m, u i * ∑ j ∈ Finset.range n, entry i j * weight j) +
        ∑ j ∈ Finset.range n, v j * ∑ i ∈ Finset.range m, entry j i * weight i := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [hsym i j]
    _ ≤ (∑ i ∈ Finset.range m, (Real.pi + 1) * x i ^ 2) +
        ∑ j ∈ Finset.range n, (Real.pi + 1) * y j ^ 2 := by
      apply add_le_add
      · apply Finset.sum_le_sum
        intro i _
        have hh := mul_le_mul_of_nonneg_left (hilbert_schur_weight_sum i n)
          (div_nonneg (sq_nonneg (x i)) (weight_pos i).le)
        apply hh.trans_eq
        field_simp [(weight_pos i).ne']
      · apply Finset.sum_le_sum
        intro j _
        have hh := mul_le_mul_of_nonneg_left (hilbert_schur_weight_sum j m)
          (div_nonneg (sq_nonneg (y j)) (weight_pos j).le)
        apply hh.trans_eq
        field_simp [(weight_pos j).ne']
    _ = _ := by rw [mul_add, Finset.mul_sum, Finset.mul_sum]

end HilbertBound

end NPOracle
