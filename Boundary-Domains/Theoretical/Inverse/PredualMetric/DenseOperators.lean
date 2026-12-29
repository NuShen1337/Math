import Theoretical.Inverse.PredualMetric.PredualBounds

/-! # Predual separability gives a two-norm dense sequence of contractions -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

theorem TracePairing.dense_operators (P : TracePairing τ E) (hs : SeparableSpace E) :
    ∃ X : ℕ → R, (∀ i, ‖X i‖ ≤ 1) ∧
      ∀ Y, ‖Y‖ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ i, squareTwo τ (Y-X i) < ε := by
  let S : Set E := {z | ∃ Y, ‖Y‖ ≤ 1 ∧ P.represent Y = z}
  let _ : Nonempty S := ⟨⟨_,0,by simp,rfl⟩⟩
  obtain ⟨s,hd⟩ := exists_dense_seq S
  choose X hX he using fun n => (s n).property
  refine ⟨X,hX,?_⟩
  intro Y hy ε hε
  let z : S := ⟨P.represent Y,Y,hy,rfl⟩
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hd z (ε/2) (by positivity)
  change dist (P.represent Y) (s i).val < _ at hi
  rw [← he i,dist_eq_norm,← map_sub] at hi
  have hu : ‖Y-X i‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hX i])
  have hp := P.lower (Y-X i)
  exact ⟨i,hp.trans_lt ((mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans_lt
    (by linarith))⟩

end BoundaryDomains.Tracial
