import Paper.Bounds.Spectra.TwoReadings

/-! # The Gram example with one row and no edges -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Reduction Factor Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}
variable {V : Type} {E : V → V → Prop} {r : V → ℕ}
  {e : (Σ v, Fin (r v)) ≃ Fin n} {Δ : ℕ}

theorem one_row (F : Coeff) (e : (Σ _ : V, Fin 1) ≃ Fin n) (hn : 0 < n)
    (he : ∀ u v, ¬ E u v) :
    ∃ g : Gram F E, g.size = n ∧ (∀ i j, g.mat i j = 1) ∧ above g.psd 0 = 1 := by
  let X : Block ℂ 1 n := Matrix.of fun _ _ => 1
  have hx (i j) : (Xᴴ*X) i j = 1 := by simp [X,Matrix.mul_apply]
  have hi (u : V) : block ℂ e u u (Xᴴ*X) = 1 := by
    ext i j
    have hij := Subsingleton.elim i j
    subst j
    rw [Matrix.one_apply_eq]
    exact hx _ _
  let g : Gram F E := ⟨n,hn,_,e,Xᴴ*X,posSemidef_conjTranspose_mul_self X,
    fun i j => (hx i j).symm ▸ F.one,hi,fun u v h => (he u v h).elim⟩
  refine ⟨g,rfl,hx,le_antisymm ?_ (above_pos g zero_lt_one)⟩
  rw [above_zero]
  exact (rank_mul_le_right _ _).trans (by simpa using X.rank_le_card_height)

theorem single_value {F : Coeff} (g : Gram F E) (h : above g.psd 0 = 1) :
    ∃ j, g.psd.isHermitian.eigenvalues j = g.size ∧
      ∀ i, i ≠ j → g.psd.isHermitian.eigenvalues i = 0 := by
  obtain ⟨j,hj⟩ := card_eq_one.mp h
  have he (i) (hi : i ≠ j) : g.psd.isHermitian.eigenvalues i = 0 := by
    refine le_antisymm (not_lt.mp fun hh => ?_) (g.psd.eigenvalues_nonneg i)
    have hc : i ∈ univ.filter (fun i => 0 < g.psd.isHermitian.eigenvalues i) :=
      mem_filter.mpr ⟨mem_univ i,hh⟩
    rw [hj,mem_singleton] at hc
    exact hi hc
  refine ⟨j,?_,he⟩
  have ht := (eigenList g).trace
  change ∑ i, g.psd.isHermitian.eigenvalues i = (g.size:ℝ) at ht
  rw [sum_eq_single_of_mem j (mem_univ _) (fun i _ => he i)] at ht
  exact ht

end BoundaryDomains.Bounds.Spectral
