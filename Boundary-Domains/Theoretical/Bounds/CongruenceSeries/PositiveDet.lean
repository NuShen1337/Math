import Theoretical.Bounds.CongruenceSeries.DetAmplify

/-! # Six copies of a real unitary produce a rotation -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem repeat_unit (n : ℕ) (hu : M ∈ unitary (Square s)) :
    amplify n M ∈ unitary (Square (s*n)) := by
  have h : (amplify n M)ᴴ * amplify n M = 1 := by
    rw [← amplify_star,← amplify_mul,show Mᴴ*M=1 from hu.1,← Factor.repeat_eq,Factor.repeat_one]
  exact ⟨h,mul_eq_one_comm.mp h⟩

theorem six_rotation (hm : Entries .real M) (hu : M ∈ unitary (Square s)) :
    ∃ A : Mat (s*6), rotation A ∧ embedReal A = amplify 6 M := by
  have he := Compiler.amplified_entries hm 6
  refine ⟨_,⟨real_orthogonal he (repeat_unit 6 hu),?_⟩,real_rep he⟩
  apply Complex.ofReal_injective
  rw [real_det he,six_det hm hu,Complex.ofReal_one]

end BoundaryDomains.Bounds.Capacity
