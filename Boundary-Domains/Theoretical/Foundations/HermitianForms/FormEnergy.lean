import Theoretical.Foundations.HermitianForms.RelativeTrace

/-! # A dimension-free estimate for the energy of a pair of forms -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped ComplexOrder ComplexConjugate
open RankCost

variable {d : ℕ}

theorem square_diag {Y : Sq d} (h : Y.IsHermitian) (i : Fin d) :
    ((Y*Y) i i).re = ∑ j, Complex.normSq (Y i j) := by
  have he (j : Fin d) : Y j i = conj (Y i j) := congrArg (fun M : Sq d => M j i) h.eq.symm
  rw [Matrix.mul_apply,Complex.re_sum]
  exact sum_congr rfl (fun j _ => by rw [he,Complex.mul_conj,Complex.ofReal_re])

theorem square_norm {Y : Sq d} (h : Y.IsHermitian) :
    trSquare Y = ∑ i, ∑ j, Complex.normSq (Y i j) := by
  rw [trSquare,trace,Complex.re_sum]
  exact sum_congr rfl (fun i _ => square_diag h i)

theorem norm_symmetric {Y : Sq d} (h : Y.IsHermitian) (i j : Fin d) :
    Complex.normSq (Y j i) = Complex.normSq (Y i j) := by
  have he : Y j i = conj (Y i j) := congrArg (fun M : Sq d => M j i) h.eq.symm
  rw [he,Complex.normSq_conj]

theorem contractive_row {Y : Sq d} (h : Y.IsHermitian)
    (hp : (1+Y).PosSemidef) (hm : (1-Y).PosSemidef) (i : Fin d) :
    ∑ j, Complex.normSq (Y i j) ≤ 1 := by
  have h0 := (hp.conjTranspose_mul_mul_same (1-Y)).add (hm.conjTranspose_mul_mul_same (1+Y))
  rw [conjTranspose_sub,conjTranspose_add,conjTranspose_one,h.eq] at h0
  have he : (1-Y)*(1+Y)*(1-Y)+(1+Y)*(1-Y)*(1+Y) =
      (1-Y*Y)+(1-Y*Y) := by noncomm_ring
  rw [he] at h0
  have ht := (Complex.le_def.mp (h0.diag_nonneg (i := i))).1
  rw [← square_diag h i]
  simp only [Complex.zero_re,Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply_eq,Complex.add_re,
    Complex.sub_re,Complex.one_re] at ht
  linarith

theorem scalar_row (a b : ℝ) :
    1 ≤ 9*((1-a)*(1-b)+(a-1/3)^2+(b-1/3)^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a+b-10/9)]

theorem weighted_row {Y : Sq d} (h : Y.IsHermitian)
    (hp : (1+Y).PosSemidef) (hm : (1-Y).PosSemidef) (a : Fin d → ℝ) :
    (∑ i, ∑ j, (a i-1/3)^2 * Complex.normSq (Y i j)) ≤ ∑ i, (a i-1/3)^2 := by
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg _) (contractive_row h hp hm i)

theorem weighted_column {Y : Sq d} (h : Y.IsHermitian)
    (hp : (1+Y).PosSemidef) (hm : (1-Y).PosSemidef) (a : Fin d → ℝ) :
    (∑ i, ∑ j, (a j-1/3)^2 * Complex.normSq (Y i j)) ≤ ∑ i, (a i-1/3)^2 := by
  rw [Finset.sum_comm]
  refine le_trans ?_ (weighted_row h hp hm a)
  refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  rw [norm_symmetric h i j]

theorem weighted_energy {Y : Sq d} (h : Y.IsHermitian)
    (hp : (1+Y).PosSemidef) (hm : (1-Y).PosSemidef) (a : Fin d → ℝ) :
    trSquare Y ≤ 9*(∑ i, ∑ j, (1-a i)*(1-a j)*Complex.normSq (Y i j)) +
      18*(∑ i, (a i-1/3)^2) := by
  have hb (i j : Fin d) := mul_le_mul_of_nonneg_right (scalar_row (a i) (a j))
    (Complex.normSq_nonneg (Y i j))
  have hx := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => hb i j))
  simp only [one_mul,mul_assoc (9:ℝ),add_mul,Finset.sum_add_distrib,← Finset.mul_sum] at hx
  rw [square_norm h]
  have hr := weighted_row h hp hm a
  simp only [← Finset.mul_sum] at hr
  linarith [weighted_column h hp hm a]

end BoundaryDomains.Forms
