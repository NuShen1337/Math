import Theoretical.Inverse.Allocation.IsometricPair

/-! # Unitary transport by filling the two complements -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem null_cross {P A B : Square d} (hp : IsProjection P)
    (ha : P*A=A) (hb : (1-P)*B=B) : Aᴴ*B=0 := by
  have h := congrArg Matrix.conjTranspose ha
  rw [conjTranspose_mul,hp.hermitian] at h
  rw [sub_mul,one_mul] at hb
  rw [← h,Matrix.mul_assoc,sub_eq_self.mp hb,mul_zero]

theorem unitary_pair {P Q : Square d} (hp : IsProjection P) (hq : IsProjection Q)
    (he : P.rank=Q.rank) :
    ∃ U : Square d, U ∈ unitary (Square d) ∧ U*P*Uᴴ=Q := by
  obtain ⟨A,ha,ha',hp',hq'⟩ := equivalent_ranges hp hq he
  have hf : (1-P).rank=(1-Q).rank := by
    have := Residual.complement_rank hp
    have := Residual.complement_rank hq
    omega
  obtain ⟨B,hb,hb',hp'',hq''⟩ := equivalent_ranges (Residual.complement hp)
    (Residual.complement hq) hf
  have hz := null_cross hq hq' hq''
  have hw := congrArg Matrix.conjTranspose hz
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] at hw
  have h₁ : (A+B)ᴴ*(A+B) = 1 := by
    rw [conjTranspose_add,add_mul,mul_add,mul_add,hz,hw,ha,hb,zero_add,add_zero,
      add_sub_cancel]
  have h₂ := mul_eq_one_comm.mp h₁
  refine ⟨A+B,Unitary.mem_iff.mpr ⟨h₁,h₂⟩,?_⟩
  rw [mul_sub,mul_one] at hp''
  rw [sub_mul,one_mul] at hq''
  have h₃ : (A+B)*P=Q*(A+B) := by
    rw [add_mul,mul_add,hp',hq',sub_eq_self.mp hp'',sub_eq_self.mp hq'']
  rw [h₃,Matrix.mul_assoc,h₂,mul_one]

end BoundaryDomains.Minimum
