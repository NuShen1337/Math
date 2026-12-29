import Theoretical.Inverse.StackClock.StackColumns

/-! # All failed shifts are confined to the last unused block -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable (W : Split (Square d))

theorem initial_clock (p : ℚ) (i : Bool) :
    (attach W p).H*(attach W p).head i=(attach W p).head i := by
  cases i <;> simp only [attach,quad_pair,Bool.false_eq_true,↓reduceIte,quad_product,
    Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul,add_zero]

theorem advance_clock (p : ℚ) (i : Bool) :
    (attach W p).H*(attach W p).tail i -
      (p:ℂ) • ((attach W p).tail i * (attach W p).H) =
    quad 0 0 ((p:ℂ) • (W.H*W.head i-W.head i))
      ((p:ℂ) • (W.H*W.tail i-(p:ℂ) • (W.tail i*W.H))) := by
  simp only [attach,quad_pair,quad_product,qsmul,quad_sub,Matrix.zero_mul,Matrix.mul_zero,
    Matrix.mul_one,zero_add,add_zero,smul_zero,sub_zero,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

theorem low_rank (A B : Square d) : (quad 0 0 A B).rank ≤ d := by
  have he : diagonalPair ((0:Square d),(1:Square d))*quad 0 0 A B=quad 0 0 A B := by
    simp only [quad_pair,quad_product,Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,zero_add,
      add_zero]
  have hv := rank_mul_le_left (diagonalPair ((0:Square d),(1:Square d))) (quad 0 0 A B)
  rwa [he,pair_rank,rank_zero,rank_one,Fintype.card_fin,zero_add] at hv

theorem scaled_rank (x : ℂ) (A : Square d) : (x • A).rank ≤ A.rank := by
  have h := rank_mul_le_right (x • (1:Square d)) A
  rwa [Matrix.smul_mul,Matrix.one_mul] at h

end BoundaryDomains.Controller
