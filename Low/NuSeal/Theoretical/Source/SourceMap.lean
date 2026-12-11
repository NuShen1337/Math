import Theoretical.Transfer.Parameters
import MathlibImports

namespace NuSeal

open scoped BigOperators

/-- All entries are integer coefficients in the fixed coefficient basis. -/
def coeffNormSq {r : Nat} (y : Fin r → Int) : Int := ∑ i, y i ^ 2

def rowEval {r t : Nat} (S : Fin t → Fin r → Int) (y : Fin r → Int)
    (j : Fin t) : Int := ∑ i, S j i * y i

/-- Binary coefficient matrix, not a matrix of arbitrary ring representatives. -/
def BinaryMatrix {r t : Nat} (S : Fin t → Fin r → Int) : Prop :=
  ∀ j i, S j i = 0 ∨ S j i = 1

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
  have hd : q ∣ a - b := by
    have := hc.symm.dvd
    exact this
  have habs : (a - b).natAbs < q.natAbs := by
    have hqabs : |q| = q := abs_of_pos hq
    have hh : |a - b| < |q| := by simpa [hqabs] using hsmall
    simpa only [Int.abs_eq_natAbs, Int.ofNat_lt] using hh
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd habs
  omega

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

/-- Original modular verifier, written on every integer coefficient. -/
def OriginalRelation {r t z : Nat} (q B F : Int)
    (S : Fin t → Fin r → Int) (rhs : Fin t → Int)
    (x y : Fin r → Int) (filler : Fin z → Int) : Prop :=
  (∀ i, Int.ModEq q (x i) (F * y i)) ∧
  (∀ j, Int.ModEq q (rowEval S y j) (rhs j)) ∧
  coeffNormSq x + coeffNormSq y + coeffNormSq filler ≤ B ^ 2

/-- Normalized original core with exactly the original radius. -/
def CoreRelation {r t : Nat} (B F : Int)
    (S : Fin t → Fin r → Int) (rhs : Fin t → Int) (y : Fin r → Int) : Prop :=
  (∀ j, rowEval S y j = rhs j) ∧ (1 + F ^ 2) * coeffNormSq y ≤ B ^ 2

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

/-- Explicit correspondence, under precisely displayed coefficient/nonwrap bounds. -/
theorem original_core_equivalence {r t z : Nat} (q B F : Int)
    (S : Fin t → Fin r → Int) (rhs : Fin t → Int) (y : Fin r → Int)
    (hq : 0 < q) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hS : BinaryMatrix S) (hrhs : ∀ j, |rhs j| ≤ 1)
    (hfirst : (F + 1) * B < q) (hrows : r * B + 1 < q) :
    (∃ x : Fin r → Int, ∃ filler : Fin z → Int,
      OriginalRelation q B F S rhs x y filler) ↔ CoreRelation B F S rhs y := by
  constructor
  · rintro ⟨x, filler, h⟩
    exact original_to_core q B F S rhs x y filler hq hB hF hS hrhs hfirst hrows h
  · intro h
    exact ⟨(fun i => F * y i), (fun _ => 0), core_to_original q B F S rhs y h⟩

end NuSeal
