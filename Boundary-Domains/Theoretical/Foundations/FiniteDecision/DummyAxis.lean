import Statement.Foundations.FiniteDecision.InvPresentation
import Mathlib.Tactic.Module

/-! # The dummy unitary gives a nonsingular alternating matrix -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem unitary_sum {U : Square d} (h : affine U (star U) = 1) :
    U + star U = (-2/3 : ℂ) • (1 : Square d) := by
  rw [affine,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,Matrix.one_mul] at h
  calc
    U + star U = (8/3 : ℂ) • ((5/4:ℂ) • (1:Square d) + (3/8:ℂ) • (U + star U))
      - (10/3:ℂ) • (1 : Square d) := by module
    _ = _ := by rw [h];module

theorem skew_square {U : Square d} (hu : U ∈ unitary (Square d))
    (h : affine U (star U) = 1) :
    (U - star U) * (U - star U) = (-32/9:ℂ) • (1 : Square d) := by
  calc
    _ = (U+star U)*(U+star U) - (4:ℂ) • (1 : Square d) := by
      simp only [sub_mul,mul_sub,add_mul,mul_add,hu.1,hu.2]
      module
    _ = _ := by
      rw [unitary_sum h,smul_mul_assoc,Matrix.one_mul]
      module

theorem skew_det {K : Square d} (h : K*K = (-32/9:ℂ) • (1 : Square d)) : K.det ≠ 0 := by
  intro e
  have ht := congrArg Matrix.det h
  rw [det_mul,e,zero_mul,det_smul,det_one,mul_one] at ht
  exact pow_ne_zero _ (by norm_num : (-32/9:ℂ) ≠ 0) ht.symm

theorem skew_even {K : Square d} (h : Kᵀ = -K) (hn : K.det ≠ 0) : 2 ∣ d := by
  by_contra hd
  have ho := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hd)
  have ht := congrArg Matrix.det h
  rw [det_transpose,det_neg,Fintype.card_fin,ho.neg_one_pow,neg_one_mul] at ht
  exact hn (CharZero.eq_neg_self_iff.mp ht)

end BoundaryDomains.FiniteTest
