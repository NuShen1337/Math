import Theoretical.Bounds.Panel.RearPair

/-! # Six pairwise products certify the active four positions -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

theorem zero_rev (hp : IsProjection P) (hq : IsProjection Q) (h : P*Q = 0) : Q*P = 0 := by
  have he := congrArg Matrix.conjTranspose h
  rwa [conjTranspose_mul,hp.hermitian,hq.hermitian,conjTranspose_zero] at he

theorem plane_orth (h : Aᴴ * B = 0) : plane A * plane B = 0 := by
  rw [plane,plane,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,h,Matrix.zero_mul,Matrix.mul_zero]

theorem four_clique {H : Table Answer d} (hp : ∀ i, IsProjection (H i))
    (hab : H (false,false) * H (true,false) = 0)
    (hac : H (false,false) * H (false,true) = 0)
    (had : H (false,false) * H (true,true) = 0)
    (hbc : H (true,false) * H (false,true) = 0)
    (hbd : H (true,false) * H (true,true) = 0)
    (hcd : H (false,true) * H (true,true) = 0) : Clique H := by
  refine ⟨hp,?_⟩
  rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ h <;>
    first | contradiction | assumption | exact zero_rev (hp _) (hp _) (by assumption)

theorem front_columns {D : Block ℂ d s} (ha : Aᴴ*A = 1) (hb : Bᴴ*B = 1)
    (hc : Cᴴ*C = 1) (hd : Dᴴ*D = 1)
    (fa : Entries F A) (fb : Entries F B) (fc : Entries F C) (fd : Entries F D) :
    Bases (plane ∘ front A B C D) (front A B C D) ∧ (∀ i, Entries F (front A B C D i)) := by
  refine ⟨⟨?_,fun _ => rfl⟩,?_⟩
  · rintro ⟨_|_,_|_⟩ <;> simp only [front,ha,hb,hc,hd]
  · rintro ⟨_|_,_|_⟩ <;> simp only [front] <;> assumption

end BoundaryDomains.Bounds.Panels
