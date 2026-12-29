import Theoretical.Inverse.PredualMetric.PredualBounds

/-! # Countably many integer dilations are dense in the predual -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

open scoped CStarAlgebra
variable [PartialOrder R] [StarOrderedRing R]

theorem TracePairing.dense_traces (P : TracePairing τ E) (X : ℕ → R)
    (h : ∀ Y, ‖Y‖ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ i, squareTwo τ (Y-X i) < ε) :
    SeparableSpace E := by
  let A (p : ℕ × ℕ) := (p.1:ℂ) • P.represent (X p.2)
  apply SeparableSpace.of_denseRange A
  intro z
  have hz : z ∈ closure (Set.range P.represent) := P.dense z
  apply closure_minimal (t:=closure (Set.range A)) _ isClosed_closure hz
  rintro _ ⟨Y,rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt ‖Y‖
  have hn' := lt_of_le_of_lt (norm_nonneg _) hn
  let W := (n:ℂ)⁻¹ • Y
  have hw : ‖W‖ ≤ 1 := by
    rw [show W=(n:ℂ)⁻¹ • Y from rfl,norm_smul,norm_inv,Complex.norm_natCast,
      inv_mul_le_iff₀ hn',mul_one]
    exact hn.le
  obtain ⟨i,hi⟩ := h W hw ((ε/n)^2) (by positivity)
  have hh := lt_of_le_of_lt (P.upper _)
    ((Real.sqrt_lt (P.nonneg _) (show 0 ≤ ε/n by positivity)).mpr hi)
  have he : Y = (n:ℂ) • W := by
    unfold W
    rw [smul_inv_smul₀]
    exact_mod_cast (show n ≠ 0 by exact_mod_cast hn'.ne')
  refine ⟨A (n,i),Set.mem_range_self (n,i),?_⟩
  rw [map_sub] at hh
  change dist (P.represent Y) ((n:ℂ) • P.represent (X i)) < _
  rw [he,map_smul,dist_eq_norm,← smul_sub,norm_smul,Complex.norm_natCast,
    mul_comm,← lt_div_iff₀ hn']
  exact hh

end BoundaryDomains.Tracial
