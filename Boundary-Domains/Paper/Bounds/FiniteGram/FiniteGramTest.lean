import Theoretical.Bounds.FiniteGram.GramVariables
import Theoretical.Bounds.FiniteGram.GramWidths

/-! # A finite family of diagonalization tests for a capped spectral threshold -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Reduction Factor Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical ENat

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}
variable {V : Type} {E : V → V → Prop} {r : V → ℕ}
  {e : (Σ v, Fin (r v)) ≃ Fin n} {Δ : ℕ}

variable {τ : ℝ}

theorem gram_cost_le (E : V → V → Prop) (d : ℕ) (t τ : ℝ) :
    gramCost E t τ ≤ d ↔ ∃ g : Gram .complex E, above g.psd t ≤ d ∧ τ ≤ ratio g t := by
  rw [gramCost,← ENat.lt_add_one_iff (ENat.natCast_ne_top d),iInf_lt_iff]
  constructor
  · rintro ⟨⟨g,hg⟩,he⟩
    exact ⟨g,ENat.natCast_le_natCast.mp ((ENat.lt_add_one_iff (ENat.natCast_ne_top d)).mp he),hg⟩
  · rintro ⟨g,he,hg⟩
    exact ⟨⟨g,hg⟩,(ENat.lt_add_one_iff (ENat.natCast_ne_top d)).mpr (ENat.natCast_le_natCast.mpr he)⟩

theorem finite_diagonal [Fintype V] (E : V → V → Prop) (d : ℕ) (ht : 0 ≤ t) (ht' : t < 1) (τ : ℝ) :
    gramCost E t τ ≤ d ↔
    ∃ (n m : ℕ) (r : V → ℕ) (e : (Σ v, Fin (r v)) ≃ Fin n),
      0 < n ∧ n ≤ Fintype.card V*d ∧ 0 < m ∧ m ≤ d ∧ (∀ v, r v ≤ d) ∧ τ*m ≤ n ∧
      ∃ X : Square n, DiagonalTest E e X t m := by
  rw [gram_cost_le]
  constructor
  · rintro ⟨g,hg,hu⟩
    have hm := above_pos g ht'
    exact ⟨g.size,above g.psd t,g.widths,g.labels,g.positive,cut_size g ht ht' hg,
      hm,hg,fun v => (cut_width g ht ht' v).trans hg,
      (le_div_iff₀ (Nat.cast_pos.mpr hm)).mp hu,gram_diagonal g t⟩
  · rintro ⟨n,m,r,e,hn,_,hm,hd,_,hu,X,hx⟩
    obtain ⟨g,hg,_,he⟩ := diagonal_gram hn hx
    refine ⟨g,he.le.trans hd,?_⟩
    rw [ratio,he,hg]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hm)).mpr hu

end BoundaryDomains.Bounds.Spectral
