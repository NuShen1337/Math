import Theoretical.Bounds.SpectralBounds.GramNormalize

/-! # A finite box for every block profile under a spectral cap -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Reduction Factor Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}
variable {V : Type} [Fintype V] {E : V → V → Prop} {r : V → ℕ}
  {e : (Σ v, Fin (r v)) ≃ Fin n} {Δ : ℕ}

theorem cut_width (g : Gram .complex E) (ht : 0 ≤ t) (ht' : t < 1) :
    ∀ v, g.widths v ≤ above g.psd t := by
  obtain ⟨P,_,hr,_⟩ := cut_table g ht ht'
  intro v
  rw [← hr]
  simpa using (P v).rank_le_card_height

theorem cut_size (g : Gram .complex E) (ht : 0 ≤ t) (ht' : t < 1)
    (hd : above g.psd t ≤ d) : g.size ≤ Fintype.card V * d := by
  rw [← size_sum g.labels]
  exact (sum_le_sum (s:=univ) fun v _ => (cut_width g ht ht' v).trans hd).trans_eq
    (by simp)

theorem cut_finite (E : V → V → Prop) (d : ℕ) (ht : 0 ≤ t) (ht' : t < 1) :
    Set.Finite {z | ∃ g : Gram .complex E, above g.psd t ≤ d ∧ fraction g t = z} := by
  let f := fun p : ℕ × ℕ => 1 - (p.1:ℝ)/p.2
  refine (((Set.finite_Iic d).prod (Set.finite_Iic (Fintype.card V*d))).image f).subset ?_
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨(above g.psd t,g.size),⟨hg,cut_size g ht ht' hg⟩,rfl⟩

end BoundaryDomains.Bounds.Spectral
