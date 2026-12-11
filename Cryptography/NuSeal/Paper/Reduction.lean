module

public import Statement
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Paper

open NuSeal
open scoped BigOperators

theorem coeffNormSq_nonneg {r : Nat} (y : Fin r → Int) : 0 ≤ coeffNormSq y := by
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (y i))

theorem coordinate_square_le {r : Nat} (y : Fin r → Int) (i : Fin r) :
    y i ^ 2 ≤ coeffNormSq y := by
  exact Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)

theorem coordinate_abs_le {r : Nat} (y : Fin r → Int) (B : Int)
    (hB : 0 ≤ B) (hnorm : coeffNormSq y ≤ B ^ 2) (i : Fin r) : |y i| ≤ B := by
  have h := le_trans (coordinate_square_le y i) hnorm
  nlinarith [abs_nonneg (y i), sq_abs (y i)]

theorem coeffNormSq_scale {r : Nat} (F : Int) (y : Fin r → Int) :
    coeffNormSq (fun i => F * y i) = F ^ 2 * coeffNormSq y := by
  unfold coeffNormSq
  simp only [mul_pow, Finset.mul_sum]

/-- Exact block-norm identity; arbitrary extra coordinates contribute nonnegatively. -/
theorem source_map_norm {r z : Nat} (F : Int) (y : Fin r → Int) (filler : Fin z → Int) :
    coeffNormSq (fun i => F * y i) + coeffNormSq y + coeffNormSq filler =
      (1 + F ^ 2) * coeffNormSq y + coeffNormSq filler := by
  rw [coeffNormSq_scale]
  ring

theorem remove_filler_never_increases {r z : Nat} (F : Int) (y : Fin r → Int)
    (filler : Fin z → Int) :
    (1 + F ^ 2) * coeffNormSq y ≤
      coeffNormSq (fun i => F * y i) + coeffNormSq y + coeffNormSq filler := by
  rw [source_map_norm]
  exact le_add_of_nonneg_right (coeffNormSq_nonneg filler)

/-- Integer congruence has no nonzero multiple inside the open modulus interval. -/
theorem congruence_lift (q a b : Int) (hq : 0 < q)
    (hc : Int.ModEq q a b) (hsmall : |a - b| < q) : a = b := by
  have small : (a - b).natAbs < q.natAbs := by
    simpa only [Int.abs_eq_natAbs, Int.ofNat_lt] using
      (show |a-b| < |q| by simpa [abs_of_pos hq] using hsmall)
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hc.symm.dvd small)

theorem binary_row_bound {r t : Nat} (S : Fin t → Fin r → Int)
    (y : Fin r → Int) (B : Int) (hB : 0 ≤ B) (hS : BinaryMatrix S)
    (hy : ∀ i, |y i| ≤ B) (j : Fin t) : |rowEval S y j| ≤ r * B := by
  unfold rowEval
  calc
    |∑ i, S j i * y i| ≤ ∑ i, |S j i * y i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin r, B := by
      apply Finset.sum_le_sum
      intro i _
      rcases hS j i with hz | ho
      · simp [hz, hB]
      · simpa [ho] using hy i
    _ = r * B := by simp

/-- Soundness: short original modular witnesses yield the same-radius integer core. -/
theorem original_to_core {r t z : Nat} (q B F : Int)
    (S : Fin t → Fin r → Int) (rhs : Fin t → Int)
    (x y : Fin r → Int) (filler : Fin z → Int)
    (hq : 0 < q) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hS : BinaryMatrix S) (hrhs : ∀ j, |rhs j| ≤ 1)
    (hfirst : (F + 1) * B < q) (hrows : r * B + 1 < q)
    (h : OriginalRelation q B F S rhs x y filler) :
    CoreRelation B F S rhs y := by
  rcases h with ⟨hxy, hmod, hnorm⟩
  have hx0 := coeffNormSq_nonneg x
  have hy0 := coeffNormSq_nonneg y
  have hz0 := coeffNormSq_nonneg filler
  have hx : ∀ i, |x i| ≤ B := coordinate_abs_le x B hB (by linarith)
  have hy : ∀ i, |y i| ≤ B := coordinate_abs_le y B hB (by linarith)
  have heq : x = fun i => F * y i := by
    funext i
    apply congruence_lift q _ _ hq (hxy i)
    calc
      |x i - F * y i| ≤ |x i| + |F * y i| := abs_sub _ _
      _ = |x i| + F * |y i| := by rw [abs_mul, abs_of_nonneg hF]
      _ ≤ B + F * B := add_le_add (hx i) (mul_le_mul_of_nonneg_left (hy i) hF)
      _ = (F + 1) * B := by ring
      _ < q := hfirst
  constructor
  · intro j
    apply congruence_lift q _ _ hq (hmod j)
    calc
      |rowEval S y j - rhs j| ≤ |rowEval S y j| + |rhs j| := abs_sub _ _
      _ ≤ r * B + 1 := add_le_add (binary_row_bound S y B hB hS hy j) (hrhs j)
      _ < q := hrows
  · rw [heq, source_map_norm] at hnorm
    linarith

/-- Completeness: the integer core maps back with zero filler and unchanged radius. -/
theorem core_to_original {r t z : Nat} (q B F : Int)
    (S : Fin t → Fin r → Int) (rhs : Fin t → Int) (y : Fin r → Int)
    (h : CoreRelation B F S rhs y) :
    OriginalRelation q B F S rhs (fun i => F * y i) y (fun _ : Fin z => 0) := by
  rcases h with ⟨hrow, hnorm⟩
  refine ⟨fun _ => Int.ModEq.refl _, ?_, ?_⟩
  · intro j
    rw [hrow j]
  · rw [source_map_norm]
    simpa [coeffNormSq] using hnorm

theorem _root_.Solution.block_equivalence : BlockEquivalence := by
  intro r t z q B F S rhs y hq hB hF binary rhsBound top rows
  constructor
  · rintro ⟨x, filler, key⟩
    exact original_to_core q B F S rhs x y filler hq hB hF binary rhsBound top rows key
  · intro h
    exact ⟨_, _, core_to_original q B F S rhs y h⟩

/-- The scalar ceiling choices imply the two radius comparisons used above.
The inputs need only the rounding inequalities; the modulus is handled separately. -/
theorem _root_.Solution.radius_interval : RadiusInterval := by
  intro B F R N w hF hR hw hN hmargin hlo hhi
  have hn : 0 ≤ F * R := mul_nonneg hF hR.le
  have upper : F * R ≤ B - R := by omega
  have u2 := mul_self_le_mul_self hn upper
  have rprod : 0 ≤ R * (B - R) := mul_nonneg hR.le (hn.trans upper)
  have up : (1 + F ^ 2) * R ^ 2 ≤ B ^ 2 := by nlinarith [u2, rprod]
  have lo : 0 ≤ (2 * (F * R) - B) * (2 * (F * R) + B) :=
    mul_nonneg (by omega) (by omega)
  constructor
  · exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans up
  · have extra := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 1 + F ^ 2)
    nlinarith [extra, lo, sq_pos_of_pos hR]

private theorem support_cover {r t : Nat} {S : Fin t → Fin r → ℤ}
    (binary : BinaryMatrix S) (y : Fin r → ℤ) (rows : ∀ j, rowEval S y j = 1) :
    ∀ j, ∃ i ∈ Finset.univ.filter (fun i => y i ≠ 0), S j i = 1 := by
  intro j
  by_contra h
  have hz : ∀ i, S j i * y i = 0 := by
    intro i
    rcases binary j i with hi | hi
    · simp [hi]
    · by_cases yi : y i = 0
      · simp [yi]
      · exact (h ⟨i, by simp [yi], hi⟩).elim
  have hzero : rowEval S y j = 0 := by simp [rowEval, hz]
  exact zero_ne_one (hzero.symm.trans (rows j))

private theorem support_card {r : Nat} (y : Fin r → ℤ) :
    ((Finset.univ.filter (fun i => y i ≠ 0)).card : ℤ) ≤ coeffNormSq y := by
  classical
  calc
    _ = ∑ i ∈ (Finset.univ.filter (fun i => y i ≠ 0)), (1 : ℤ) := by simp
    _ = ∑ i : Fin r, (if y i ≠ 0 then (1 : ℤ) else 0) := by rw [Finset.sum_filter]
    _ ≤ coeffNormSq y := by
      apply Finset.sum_le_sum
      intro i _
      split
      · have hh : 0 < y i ^ 2 := sq_pos_of_ne_zero (by assumption)
        omega
      · exact sq_nonneg _

theorem _root_.Solution.support_gap : SupportGap := by
  intro r t z S q B F K binary hq hB hF top bottom low high
  constructor
  · rintro ⟨c, _, rows, weight⟩
    refine ⟨fun i => F * c i, c, fun _ => 0, core_to_original q B F S _ c ⟨rows, ?_⟩⟩
    exact (mul_le_mul_of_nonneg_left weight (by positivity)).trans low
  · intro no
    rintro ⟨x, y, filler, key⟩
    obtain ⟨rows, norm⟩ := original_to_core q B F S _ x y filler hq hB hF
      binary (by simp) top bottom key
    have lower := (no _ (support_cover binary y rows)).le.trans (support_card y)
    have h := (mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ 1 + F ^ 2)).trans norm
    exact (not_lt_of_ge h) high

end Paper
