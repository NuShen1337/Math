import Theoretical.Foundations.Coefficients.Alignment
import Theoretical.Foundations.Coefficients.EntryAlgebra
import Statement.Inverse.AverageOrders.MultiplierData

/-! # Aligning equal Gram matrices completes the average on the whole space -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

theorem finish_average (hC : Entries F C) (hN : Entries F N)
    (hg : Nᴴ * N = Cᴴ * C) (hs : Nᴴ+N = Cᴴ*C+Cᴴ*C) :
    ∃ U V : unitary (Square d), Entries F U.val ∧ Entries F V.val ∧
      U.val + V.val = (2:ℂ) • C := by
  obtain ⟨W,hw,he⟩ := Alignment.align hN hC hg
  have hn : W.valᴴ * C = N := by
    rw [← he,← Matrix.mul_assoc,show W.valᴴ*W.val = 1 from W.property.1,one_mul]
  have hm : Cᴴ * W.val = Nᴴ := by rw [← hn,conjTranspose_mul,conjTranspose_conjTranspose]
  have hv : (C+C-W.val)ᴴ * (C+C-W.val) = 1 := by
    rw [conjTranspose_sub,conjTranspose_add]
    simp only [sub_mul,add_mul,mul_sub,mul_add,hn,hm,show W.valᴴ*W.val = 1 from W.property.1]
    rw [show Nᴴ = Cᴴ*C+Cᴴ*C - N from eq_sub_of_add_eq hs]
    abel
  exact ⟨W,⟨_,hv,mul_eq_one_comm.mp hv⟩,hw,(hC.add hC).sub hw,by
    change W.val + (C+C-W.val) = _
    rw [two_smul,add_sub_cancel]⟩

theorem skew_average (hc : Entries F C) (hj : Entries F T) (ha : Tᴴ = -T)
    (hm : M = Cᴴ*C) (hcomm : M*T = T*M)
    (hq : M*M*(1-T*T) = M) :
    ∃ U V : unitary (Square d), Entries F U.val ∧ Entries F V.val ∧
      U.val + V.val = (2:ℂ) • C := by
  have hs : Mᴴ = M := by rw [hm,conjTranspose_mul,conjTranspose_conjTranspose]
  have hf : Entries F M := hm.symm ▸ hc.star.mul hc
  refine finish_average hc (hf.add (hj.mul hf)) ?_ ?_
  · rw [conjTranspose_add,conjTranspose_mul,ha,hs,← hm,mul_neg,hcomm]
    rw [mul_sub] at hq
    have he : M * (T*M) = T*M*M := by rw [← Matrix.mul_assoc,hcomm]
    have hh : T*M*(T*M) = M*M*(T*T) := by
      calc
        _ = M*T*(M*T) := by rw [hcomm]
        _ = M*(T*M)*T := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [← hcomm]; simp only [Matrix.mul_assoc]
    simp only [add_mul,neg_mul,mul_add,he,hh]
    rw [Matrix.mul_one] at hq
    exact Eq.trans (by abel) hq
  · rw [conjTranspose_add,conjTranspose_mul,ha,hs,← hm,mul_neg,hcomm]
    abel

end BoundaryDomains.Factor
