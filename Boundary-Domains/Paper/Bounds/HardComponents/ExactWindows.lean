import Theoretical.Bounds.HardComponents.MetricCoordinates

/-! # The hard and soft tests in unsquared coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V K : Type} [RCLike K] {s Δ d m n R : ℕ} {r : V → ℕ} {ε Φ : ℝ}

theorem gram_window (A : Test V s Δ) (X : Frames K d r) (Y : Frames K m r)
    (he : 0 ≤ ε) :
    GramFits A X Y ε ↔ Ortho Y ∧
      (∀ u v, A.hardGraph.Adj u v → cross Y (u,v) = cross X (u,v)) ∧
      ∀ u v, A.graph.Adj u v → ¬ A.hardGraph.Adj u v →
        ‖cross Y (u,v) - cross X (u,v)‖ ≤ ε := by
  constructor
  · rintro ⟨hy,h⟩
    exact ⟨hy,fun u v huv => (h u v huv.1).1 huv.2,fun u v huv _ => (h u v huv).2⟩
  · rintro ⟨hy,hh,hs⟩
    refine ⟨hy,fun u v huv => ⟨fun hf => hh u v ⟨huv,hf⟩,?_⟩⟩
    by_cases h : A.hardGraph.Adj u v
    · rwa [hh u v h,sub_self,norm_zero]
    · exact hs u v huv h

theorem metric_window (A : Test V s Δ) (X : V → Block ℝ d 1) (Y : V → Block ℝ m 1)
    (he : 0 ≤ ε) :
    MetricFits A X Y ε ↔
      (∀ u v, A.hardGraph.Adj u v →
        dist (point (Y u)) (point (Y v)) = dist (point (X u)) (point (X v))) ∧
      ∀ u v, A.graph.Adj u v → ¬ A.hardGraph.Adj u v →
        dist (point (Y u)) (point (Y v)) ∈ Set.Icc (dist (point (X u)) (point (X v)))
          ((1+ε)*dist (point (X u)) (point (X v))) := by
  unfold MetricFits
  simp only [point_distance,sq_eq_sq₀ dist_nonneg dist_nonneg,
    distance_window dist_nonneg dist_nonneg he,Set.mem_Icc]
  constructor
  · intro h
    exact ⟨fun u v huv => (h u v huv.1).1 huv.2,fun u v huv _ => (h u v huv).2⟩
  · rintro ⟨hh,hs⟩ u v huv
    refine ⟨fun hf => hh u v ⟨huv,hf⟩,?_⟩
    by_cases h : A.hardGraph.Adj u v
    · rw [hh u v h]
      exact ⟨le_rfl,le_mul_of_one_le_left dist_nonneg (by linarith)⟩
    · exact hs u v huv h

end BoundaryDomains.Bounds.Worst
