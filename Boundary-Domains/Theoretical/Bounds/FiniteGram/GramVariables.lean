import Theoretical.Bounds.FiniteGram.CountAbove
import Theoretical.Bounds.FiniteGram.RelabelDiagonal
import Theoretical.Bounds.EdgeCorrection.EdgeRoot

/-! # Equivalence between Gram witnesses and finite real algebraic tests -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Reduction Factor Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}
variable {V : Type} {E : V → V → Prop} {r : V → ℕ}
  {e : (Σ v, Fin (r v)) ≃ Fin n} {Δ : ℕ}

theorem gram_diagonal (g : Gram .complex E) (t : ℝ) :
    ∃ X : Square g.size, DiagonalTest E g.labels X t (above g.psd t) := by
  have h := g.psd
  let X := CFC.sqrt g.mat
  have hv : Xᴴ * X = g.mat := by
    rw [show X = CFC.sqrt g.mat by rfl,(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self _ h.nonneg]
  have hm : above g.psd t ≤ g.size := by
    simpa only [above,card_univ,Fintype.card_fin] using (card_filter_le (s:=univ) (p:=fun i => t < h.isHermitian.eigenvalues i))
  obtain ⟨σ,hσ⟩ := (first_labels h.isHermitian.eigenvalues t hm).mp rfl
  refine ⟨X,?_⟩
  rw [DiagonalTest,hv]
  exact ⟨g.identity,g.edges,hm,h.isHermitian.eigenvectorUnitary.val,
    h.isHermitian.eigenvalues,σ,coe_star_mul_self _,h.isHermitian.spectral_theorem,
    h.eigenvalues_nonneg,hσ⟩

theorem diagonal_gram (hn : 0 < n) (ha : DiagonalTest E e X t m) :
    ∃ g : Gram .complex E, g.size = n ∧ g.widths = r ∧ above g.psd t = m := by
  obtain ⟨hi,he,hm,U,s,σ,hu,hg,_,hσ⟩ := ha
  let g : Gram .complex E := ⟨n,hn,r,e,Xᴴ*X,posSemidef_conjTranspose_mul_self X,
    fun _ _ => by simp [Coeff.admits],hi,he⟩
  refine ⟨g,rfl,rfl,?_⟩
  exact (count_above g.psd hu hg t).trans ((first_labels s t hm).mpr ⟨σ,hσ⟩)

end BoundaryDomains.Bounds.Spectral
