import Statement.Bounds.Panel.PanelData
import Theoretical.Foundations.Reader.CliqueRank
import Theoretical.Foundations.Coefficients.EntryAlgebra
import Theoretical.Foundations.Corners.ResidualVertex

/-! # Completing the unused sector by one projection and six zeros -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

theorem filler_field {H : Table Answer d} (hf : ∀ i, Entries F (H i)) (j : Fin 7) :
    Entries F (filler H (.inr j)) := by
  simp only [filler,Sum.elim_inr]
  split
  · exact (Entries.one F).sub (Entries.sum univ (fun i _ => hf i))
  · exact Entries.zero F

theorem filler_clique {H : Table Answer d} (hc : Clique H) : Clique (filler H) := by
  have hr (i : Answer) : H i * (∑ j, H j) = H i := by
    have he := congrArg Matrix.conjTranspose (hc.left i)
    rwa [conjTranspose_mul,hc.projection.hermitian,(hc.proj _).hermitian] at he
  constructor
  · rintro (i|j)
    · exact hc.proj i
    · simp only [filler,Sum.elim_inr]
      split
      · exact Residual.complement hc.projection
      · exact projection_zero _
  · rintro (i|i) (j|j) h
    · exact hc.orth i j (fun he => h (congrArg Sum.inl he))
    · simp only [filler,Sum.elim_inl,Sum.elim_inr]
      split <;> simp [mul_sub,hr]
    · simp only [filler,Sum.elim_inl,Sum.elim_inr]
      split <;> simp [sub_mul,hc.left]
    · simp only [filler,Sum.elim_inr]
      split_ifs <;> simp_all

theorem filler_full {H : Table Answer d} (hc : Clique H) :
    totalRank (filler H) = d := by
  rw [(filler_clique hc).full_iff,Fintype.sum_sum_type]
  simp [filler]

end BoundaryDomains.Bounds.Panels
