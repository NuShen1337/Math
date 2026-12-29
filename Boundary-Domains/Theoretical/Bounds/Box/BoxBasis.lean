import Statement.Bounds.Panel.BoxData
import Theoretical.Bounds.Panel.FirstFour
import Theoretical.Bounds.Panel.FrontPair

/-! # Axes of a finite frame give a partition -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

variable [Fintype I]

theorem Box.iso (h : Box F Z) (i : I) : (Z i)ᴴ * Z i = 1 := by
  rw [h.gram,ite_eq_left rfl]

theorem Box.clique (h : Box F Z) : Clique (plane ∘ Z) := by
  exact ⟨fun i => plane_projection (h.iso i),fun i j e =>
    plane_orth (by rw [h.gram,ite_eq_right e])⟩

theorem Box.size (h : Box F Z) (i : I) : (plane (Z i)).rank = s := by
  rw [plane,rank_self_mul_conjTranspose,← rank_conjTranspose_mul_self,h.iso,rank_one,Fintype.card_fin]

theorem Box.cover (h : Box F Z) : (∑ i, plane (Z i)) = 1 := by
  apply h.clique.full_iff.mp
  simp only [totalRank,Function.comp_apply,h.size,sum_const,card_univ,smul_eq_mul]
  exact h.order.symm

theorem Box.space_entries (h : Box F Z) (i : I) : Entries F (plane (Z i)) := by
  exact (h.field i).mul (h.field i).star

end BoundaryDomains.Bounds.Panels
