import Statement.Foundations.Quartic.PolynomialData
import Theoretical.Foundations.RankObstruction.Quartic
import Mathlib.Tactic.ComputeDegree

/-! # The expanding root and its reciprocal are positive real roots -/

noncomputable section
namespace BoundaryDomains.RankCost

open Complex Polynomial
open scoped Classical ComplexConjugate

theorem test_degree : testPolynomial.natDegree = 4 := by
  unfold testPolynomial
  compute_degree!

theorem test_monic : testPolynomial.Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one 4 test_degree.le ?_
  simp [testPolynomial,coeff_X_pow,coeff_X,coeff_one]

theorem same_trace {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h : z+z⁻¹ = w+w⁻¹) : w = z ∨ w = z⁻¹ := by
  have he : (w-z)*(w-z⁻¹) = 0 := by
    calc
      _ = w^2-(z+z⁻¹)*w+z*z⁻¹ := by ring
      _ = 0 := by rw [h,add_mul,inv_mul_cancel₀ hw,mul_inv_cancel₀ hz];ring
  exact (mul_eq_zero.mp he).imp sub_eq_zero.mp sub_eq_zero.mp

theorem conj_pair {z : ℂ} (hz : z ≠ 0)
    (h : conj (z+z⁻¹) = z+z⁻¹) : conj z = z ∨ conj z = z⁻¹ := by
  exact same_trace hz ((_root_.map_ne_zero (starRingEnd ℂ)).mpr hz)
    (by rw [← map_inv₀,← map_add,h])

theorem real_expanding :
    ∃ r : ℝ, 3/2 < r ∧ (r:ℂ)+(r:ℂ)⁻¹ = largeTrace := by
  obtain ⟨z,hz,h⟩ := expanding_root
  have hn : z ≠ 0 := by intro he;norm_num [he] at hz
  have hi : ‖z⁻¹‖ < 1 := by rw [norm_inv];exact inv_lt_one_of_one_lt₀ (by linarith)
  have hr : (z.re:ℂ) = z := Complex.conj_eq_iff_re.mp
    ((conj_pair hn (by rw [h];unfold largeTrace;rw [show (2:ℂ) = 1+1 by norm_num,map_div₀,map_add,map_add,map_one,conj_ofReal])).resolve_right
      (fun he => by rw [← he,norm_conj] at hi;linarith))
  refine ⟨z.re,?_,by rw [hr,h]⟩
  have hx : z.re + z.re⁻¹ = (1+Real.sqrt 13)/2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add,Complex.ofReal_inv,hr,h]
    simp [largeTrace]
  have hp : 0 < z.re := by
    by_contra! hl
    linarith [inv_nonpos.mpr hl,Real.sqrt_nonneg 13]
  rwa [← hr,Complex.norm_real,Real.norm_of_nonneg hp.le] at hz

theorem test_root {z : ℂ} (hz : z ≠ 0) (h : z + z⁻¹ = largeTrace) :
    aeval z testPolynomial = 0 := by
  have hh : (Real.sqrt 13 : ℂ)^2 = 13 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)
  have hk : largeTrace^2 - largeTrace - 3 = 0 := by
    unfold largeTrace
    linear_combination hh/4
  have hq : z^2 - largeTrace*z + 1 = 0 := by
    rw [← h,add_mul,inv_mul_cancel₀ hz];ring
  simp only [testPolynomial,map_add,map_sub,map_pow,aeval_X,map_one]
  linear_combination (z^2+(largeTrace-1)*z+1)*hq+z^2*hk

end BoundaryDomains.RankCost
