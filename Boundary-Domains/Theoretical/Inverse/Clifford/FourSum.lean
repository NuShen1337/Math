import Theoretical.Inverse.Clifford.TensorSquare

/-! # Cancellation of mixed terms in the square of four skew operators -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

variable {H : Fin 4 → Square d} {g : Fin 4 → Square k}

theorem quad_cancel (T : Fin 4 → Square d)
    (h : ∀ i j, i < j → T i*T j = -(T j*T i)) :
    (T 0 + T 1 + T 2 + T 3)*(T 0 + T 1 + T 2 + T 3) =
      T 0*T 0 + T 1*T 1 + T 2*T 2 + T 3*T 3 := by
  simp only [add_mul,mul_add,h 0 1 (by decide),h 0 2 (by decide),h 0 3 (by decide),
    h 1 2 (by decide),h 1 3 (by decide),h 2 3 (by decide)]
  abel

theorem skew_square (hh : ∀ i j, H i * H j = H j * H i)
    (hg : ∀ i, g i * g i = -1)
    (he : ∀ i j, i < j → g i * g j = -(g j * g i)) :
    skewTensor H g * skewTensor H g =
      -repeatMap k (H 0*H 0+H 1*H 1+H 2*H 2+H 3*H 3) := by
  have h (i j) (hij : i < j) : tensor (H i) (g i)*tensor (H j) (g j) =
      -(tensor (H j) (g j)*tensor (H i) (g i)) := by
    rw [tensor_mul,tensor_mul,hh i j,he i j hij,tensor_neg]
  unfold skewTensor
  rw [quad_cancel (fun i => tensor (H i) (g i)) h]
  simp only [tensor_mul,hg,tensor_neg,tensor_repeat,repeat_eq,map_add]
  abel

theorem skew_tensor_star (hh : ∀ i, (H i).IsHermitian) (hg : ∀ i, (g i)ᴴ = -g i) :
    (skewTensor H g)ᴴ = -skewTensor H g := by
  simp only [skewTensor,conjTranspose_add,tensor_star,hg,fun i => (hh i).eq,tensor_neg]
  abel

theorem skew_tensor_comm (g : Fin 4 → Square k) (hm : ∀ i, M*H i = H i*M) :
    repeatMap k M * skewTensor H g = skewTensor H g * repeatMap k M := by
  simp only [skewTensor,← tensor_repeat,add_mul,mul_add,tensor_mul,hm,mul_one,one_mul]

end BoundaryDomains.Factor
