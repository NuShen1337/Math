import Theoretical.Inverse.RankIdeal.RankStar

/-! # The spectral idempotent of the imaginary unit in the rank quotient -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open RankRing

variable {D : Tower} {J : D.Space}

theorem star_scalar (D : Tower) (z : ℂ) :
    star (algebraMap ℂ D.Space z) = algebraMap ℂ _ (star z) := by
  have he (v : ℂ) : algebraMap ℂ D.Space v = D.reduce (algebraMap ℂ D.Rows v) :=
    (Ideal.Quotient.mk_algebraMap ℂ D.ideal v).symm
  rw [he,he,reduce_star]
  exact congrArg _ (by rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    star_smul,star_one])

theorem sign_projection (hj : J ∈ unitary D.Space) (hs : J*J = -1) :
    let P := (2:ℂ)⁻¹ • (1 + (-Complex.I) • J)
    star P = P ∧ P * P = P ∧ J * P = Complex.I • P ∧
      ∀ X : D.Space, Commute J X → Commute P X := by
  let K := (-Complex.I) • J
  let P := (2:ℂ)⁻¹ • (1+K)
  have hJ : star J = -J := by
    calc
      _ = star J * (J * -J) := by rw [mul_neg,hs,neg_neg,mul_one]
      _ = -J := by rw [← mul_assoc,hj.1,one_mul]
  have hk : star K = K := by
    unfold K
    rw [Algebra.smul_def,star_mul,star_scalar,hJ,(Algebra.commutes _ _).symm]
    simp
  have hk' : K * K = 1 := by
    unfold K
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,neg_mul_neg,Complex.I_mul_I,hs,neg_one_smul,
      neg_neg]
  have hkP : K*P = P := by
    unfold P
    rw [mul_smul_comm,mul_add,mul_one,hk',add_comm]
  change star P = P ∧ P * P = P ∧ J * P = Complex.I • P ∧ _
  refine ⟨?_,?_,?_,fun X hX => ((Commute.one_left X).add_left (hX.smul_left _)).smul_left _⟩
  · unfold P
    rw [Algebra.smul_def,star_mul,star_scalar,star_add,star_one,hk,(Algebra.commutes _ _).symm]
    simp
  · exact (show (2:ℂ)⁻¹ • (1+K) * P = P by
      rw [smul_mul_assoc,add_mul,one_mul,hkP,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)])
  · rw [← hkP,← mul_assoc]
    rw [show J * K = Complex.I • (1:D.Space) by
      unfold K; rw [mul_smul_comm,hs,neg_smul,smul_neg,neg_neg]]
    rw [smul_mul_assoc,one_mul,hkP]

end BoundaryDomains.Moment
