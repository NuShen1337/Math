import Paper.Bounds.HeightExamples.OneRow

/-! # An edgeless graph attains full score in order one and has one large eigenvalue -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Reduction Factor Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}
variable {V : Type} [Fintype V] {E : V → V → Prop} {r : V → ℕ}
  {e : (Σ v, Fin (r v)) ≃ Fin n} {Δ : ℕ}

open Filter Topology LogPotential

theorem empty_optimum (F : Coeff) (he : ∀ u v, ¬ E u v) (hw : 0 ≤ w) :
    optimum F E 1 w = Fintype.card V := by
  let P : Table V 1 := fun _ => 1
  have hp : Fits F E w P := by
    refine ⟨fun u => ⟨by simp [P],by simp [P]⟩,?_,fun u v h => (he u v h).elim⟩
    intro u i j
    obtain rfl := Subsingleton.elim i j
    change F.admits ((1 : Square 1) i i)
    rw [Matrix.one_apply_eq]
    exact F.one
  have hs : score P = Fintype.card V := by
    simp [P,score,totalRank]
  refine le_antisymm ?_ ?_
  · exact csSup_le (scores_nonempty F E 1 hw) (by rintro _ ⟨Q,_,rfl⟩; exact score_le Q)
  · exact le_csSup (scores_bdd _ _ _ _) ⟨P,hp,hs⟩

theorem empty_log [Nonempty V] (F : Coeff) (he : ∀ u v, ¬ E u v) :
    ∃ g : Gram F E, g.size = Fintype.card V ∧ (∀ i j, g.mat i j = 1) ∧
      (∃ j, g.psd.isHermitian.eigenvalues j = Fintype.card V ∧
        ∀ i, i ≠ j → g.psd.isHermitian.eigenvalues i = 0) ∧
      fraction g 0 = 1 - 1/(Fintype.card V:ℝ) ∧
      Tendsto (fun s => potential s (eigenList g)) (𝓝[>] 0)
        (𝓝 (1 - 1/(Fintype.card V:ℝ))) := by
  let e : (Σ _ : V, Fin 1) ≃ Fin (Fintype.card V) := Fintype.equivOfCardEq (by simp)
  obtain ⟨g,hs,hx,ha⟩ := one_row F e Fintype.card_pos he
  obtain ⟨j,hj,ha'⟩ := single_value g ha
  have hz : fraction g 0 = 1 - 1/(Fintype.card V:ℝ) := by
    rw [fraction,ha,hs,Nat.cast_one]
  exact ⟨g,hs,hx,⟨j,hj.trans (congrArg Nat.cast hs),ha'⟩,hz,hz ▸ finite_reading g⟩

end BoundaryDomains.Bounds.Spectral
