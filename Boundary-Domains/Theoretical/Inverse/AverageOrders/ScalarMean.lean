import Statement.Inverse.AverageOrders.MultiplierData
import Theoretical.Inverse.Forms.RepeatMap
import Theoretical.Foundations.Coefficients.Alignment

/-! # The deviation of the two unitaries at the scalar one eighth -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix
open scoped Matrix.Norms.L2Operator Classical Matrix ComplexOrder ComplexConjugate

variable {d k m n : ℕ} {F : Coeff} {c : ℚ}

theorem eight_norm (U : unitary (Square d)) :
    ((8:ℂ) • U.val)ᴴ * ((8:ℂ) • U.val) = (64:ℂ) • (1 : Square d) := by
  have h : U.valᴴ * U.val = 1 := U.property.1
  rw [conjTranspose_smul,smul_mul_assoc,mul_smul_comm,h,smul_smul]
  norm_num

theorem skew_gram (B : Square d)
    (hp : (1+B)ᴴ*(1+B) = (64:ℂ) • (1 : Square d))
    (hn : (1-B)ᴴ*(1-B) = (64:ℂ) • (1 : Square d)) :
    Bᴴ = -B ∧ Bᴴ*B = (63:ℂ) • (1 : Square d) := by
  rw [conjTranspose_add,conjTranspose_one,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    Matrix.one_mul,Matrix.one_mul,Matrix.mul_one] at hp
  rw [conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.one_mul,Matrix.one_mul,Matrix.mul_one] at hn
  have h : (2:ℂ) • (Bᴴ+B) = 0 := by
    rw [two_smul]
    calc
      _ = (1+B+(Bᴴ+Bᴴ*B))-(1-B-(Bᴴ-Bᴴ*B)) := by abel
      _ = 0 := by rw [hp,hn,sub_self]
  have he := neg_eq_of_add_eq_zero_left
    ((smul_eq_zero.mp h).resolve_left (by norm_num : (2:ℂ) ≠ 0))
  have hs : Bᴴ = -B := he.symm
  refine ⟨hs,?_⟩
  calc
    Bᴴ*B = 1+B+(Bᴴ+Bᴴ*B) - 1 := by rw [hs];abel
    _ = _ := by rw [hp,show (64:ℂ) = 63+1 by norm_num,add_smul,one_smul,add_sub_cancel_right]

theorem scalar_deviation {U V : unitary (Square d)}
    (hu : ∀ i j, F.admits (U.val i j))
    (h : U.val + V.val = (1/4:ℂ) • (1 : Square d)) :
    ∃ B : Square d, (∀ i j, F.admits (B i j)) ∧
      Bᴴ = -B ∧ Bᴴ*B = (63:ℂ) • (1 : Square d) := by
  let B := (8:ℂ) • U.val - 1
  have h8 : F.admits (8:ℂ) := by simpa using F.rational_scalar 8
  have hb : ∀ i j, F.admits (B i j) :=
    fun i j => Coeff.sub (Coeff.mul h8 (hu i j)) (Alignment.identity_field F i j)
  have hp : 1+B = (8:ℂ) • U.val := by unfold B;abel
  have hn : 1-B = (8:ℂ) • V.val := by
    have hh := congrArg (fun A => (8:ℂ) • A) h
    rw [smul_add,smul_smul,show (8:ℂ)*(1/4) = 2 by norm_num,two_smul] at hh
    unfold B
    rw [← add_sub_cancel_left ((8:ℂ) • U.val) ((8:ℂ) • V.val),hh]
    abel
  exact ⟨B,hb,skew_gram B (by rw [hp,eight_norm]) (by rw [hn,eight_norm])⟩

end BoundaryDomains.Factor
