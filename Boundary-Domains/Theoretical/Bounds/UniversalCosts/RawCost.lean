import Theoretical.Bounds.UniversalCosts.AffineCoordinates
import Theoretical.Bounds.WorstCase.TestCost
import Theoretical.Bounds.CompleteGrams.JointGram

/-! # Uniform cost bounds before any restriction on degrees or cluster sizes -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder

variable {V K : Type} [RCLike K] {s Δ d m n R : ℕ} {r : V → ℕ} {ε Φ : ℝ}

theorem gram_column_bound [Fintype V] (A : Test V s Δ) {X : Frames K d r}
    (hx : Ortho X) (he : 0 ≤ ε) : gramCost A X ε ≤ ∑ v, r v := by
  let e := Fintype.equivFin (Σ v, Fin (r v))
  let M := (Reduction.columns e X)ᴴ * Reduction.columns e X
  have hM : M.PosSemidef := posSemidef_conjTranspose_mul_self _
  have hd (v) : Reduction.block K e v v M = 1 :=
    (Reduction.block_columns e X v v).trans (hx v)
  obtain ⟨Y,hy,hh⟩ := Reduction.full_gram_blocks e hM hd
  have h : GramFits A X Y ε := by
    refine ⟨hy,fun u v _ => ?_⟩
    have eq : cross Y (u,v) = cross X (u,v) :=
      (hh u v).trans (Reduction.block_columns e X u v)
    exact ⟨fun _ => eq,by rwa [eq,sub_self,norm_zero]⟩
  refine h.cost.trans ?_
  simpa [Fintype.card_sigma] using rank_le_card_width M

theorem metric_affine_bound [Fintype V] (A : Test V s Δ) (X : V → Block ℝ d 1)
    (he : 0 ≤ ε) : metricCost A X ε ≤ Fintype.card V - 1 := by
  obtain ⟨m,U,b,Y,hm,hu,h⟩ := affine_chart X
  have hf : MetricFits A X Y ε := by
    intro u v _
    rw [affine_distances hu h]
    exact ⟨fun _ => rfl,le_rfl,le_mul_of_one_le_left (energy_nonneg _) (by nlinarith)⟩
  exact hf.cost.trans hm

theorem gram_value_bound (he : 0 ≤ ε) (h : m ∈ gramValues K s Δ n R ε) :
    m ≤ n * R := by
  obtain ⟨V,hV,A,d,r,X,rfl,hr,hx,rfl⟩ := h
  refine (gram_column_bound A hx he).trans ?_
  simpa using sum_le_sum (s := univ) (fun v _ => (hr v).2)

theorem metric_value_bound (he : 0 ≤ ε) (h : m ∈ metricValues s Δ n Φ ε) :
    m ≤ n - 1 := by
  obtain ⟨V,hV,A,d,X,rfl,_,rfl⟩ := h
  exact metric_affine_bound A X he

end BoundaryDomains.Bounds.Worst
