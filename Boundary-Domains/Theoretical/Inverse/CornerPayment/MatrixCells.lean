import Theoretical.Inverse.CornerPayment.CompressRanges
import Statement.Inverse.CornerPayment.SlotCost

/-! # An amplified corner table with exactly the required field of entries -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : SimpleGraph (Fin n)} {e : Finset (Fin n × Fin n)} {D : Scale (Square d)}

open Factor

theorem corner_table {g : Fin n → Square d} (hp : Entries F P)
    (hg : Packed G.Adj g) (hi : ∀ i, P*g i=g i) (hf : ∀ i, Entries F (g i)) :
    ∃ k : ℕ, 0 < k ∧ ∃ f : Fin n → Square (P.rank*k),
      Fits F G.Adj 0 f ∧ ∀ i, (g i).rank*k ≤ (f i).rank := by
  obtain ⟨k,hk,ha⟩ := common_amplification F
  obtain ⟨U,_,hu,_,_,he,_⟩ := ha _ _ P hp
  let a := fun i => repeatMap k (g i)
  have h₁ (i) : U*Uᴴ*a i=a i := by
    have hx : repeatMap k P * a i=a i := by unfold a; rw [← repeat_mul,hi]
    rw [← hx,← Matrix.mul_assoc,Matrix.mul_assoc U Uᴴ,he]
  have h₂ (i) : IsProjection (a i) := by
    unfold a
    have hy := matrix_proj.mp (hg.proj i)
    exact ⟨by rw [← repeat_star,hy.hermitian],by rw [← repeat_mul,hy.idem]⟩
  refine ⟨k,hk,fun i => Uᴴ*a i*U,⟨fun i => ⟨compress_adj (h₂ i),?_⟩,?_,?_⟩,?_⟩
  · rw [compress_mul (h₁ i),(h₂ i).idem]
  · exact fun i => compress_entries (F:=F) (repeat_field _ (hf i)) hu
  · intro i j h
    rw [compress_mul (h₁ j)]
    unfold a
    rw [← repeat_mul,hg.edge i j h,repeat_eq,show amplify k (0 : Square d)=0 from map_zero _,Matrix.mul_zero,Matrix.zero_mul,norm_zero]
  · intro i
    rw [← repeat_rank]
    exact compress_rank (h₁ i) (h₂ i)

end BoundaryDomains.Payment
