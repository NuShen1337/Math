import Theoretical.Bounds.Weights.GramLower
import Paper.Bounds.Sparse.OrdinaryEdges
import Paper.Bounds.Sparse.PortLinks

/-! # The projection estimate with indices restricted to the actual ports -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
variable {k m r : ℕ} {K : Type} [RCLike K] {C D κ ξ : ℝ}
  {T : Fin k → Finset (Fin k × Fin k)}

/-- III 6.3 uses the scalar inequality and the edge count. The count forces
a nonnegative budget since each cluster has at least one port. -/
theorem projection_moment (hk : 2 ≤ k) (hc : 0 ≤ C)
    (hen : ∀ i e, e ∈ T i → i ≠ e.1 ∧ i ≠ e.2)
    (hsize : ∀ i, 2 * ((T i).card:ℝ) ≤ (k-1:ℝ)*D)
    (ht : ∀ i, Poincare (partners i) (T i) C)
    (hr : 0 < r) (hκ : 0 ≤ κ) (hξ : 0 ≤ ξ)
    (P : ↥(off k) → Block K m m)
    (hp : ∀ x, IsProjection (P x) ∧ (P x).rank = r)
    (hi : ∀ x y : ↥(off k), x.val.1 = y.val.1 → (x.val.2,y.val.2) ∈ T x.val.1 →
      energy (P x-P y) ≤ (r:ℝ)*κ)
    (he : ∀ x y : ↥(off k), x.val.swap = y.val →
      RCLike.re (P x * P y).trace ≤ (r:ℝ)*ξ) :
    (k:ℝ)*r / (1 + (k-1:ℝ) * (6*(C*D*κ) + 3*ξ)) ≤ m := by
  have hD : 0 ≤ D := by
    have hpos : (0:ℝ) < k - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < k by omega))
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_zero]
    exact le_trans (by positivity) (hsize ⟨0, by omega⟩)
  have tests : ClusterTests T C D := ⟨hk, hc, hD, hen, hsize, ht⟩
  have mem (i j : Fin k) (h : i ≠ j) : (i,j) ∈ off k := by
    simp [off, Finset.mem_offDiag, h]
  let Q (i j : Fin k) := if h : i ≠ j then P ⟨(i,j), mem i j h⟩ else 0
  apply tests.lower Q hr hκ hξ
  · intro i j h
    simpa only [Q, dite_eq_left h] using hp ⟨(i,j), mem i j h⟩
  · intro i e h
    obtain ⟨ha, hb⟩ := hen i e h
    simpa only [Q, dite_eq_left ha, dite_eq_left hb] using
      hi ⟨(i,e.1), mem _ _ ha⟩ ⟨(i,e.2), mem _ _ hb⟩ rfl h
  · intro i j h
    simp only [Q, dite_eq_left h, dite_eq_left h.symm, pair, (hp _).1.hermitian]
    exact he _ _ rfl

/-- For each k, fix the graph before choosing the field, ranks,
projections or error tolerances. -/
theorem moment_graph (hk : 2 ≤ k) :
    ∃ T : Fin k → Finset (Fin k × Fin k),
      (∀ i e, e ∈ T i → e.1 < e.2) ∧
      (∀ i e, e ∈ T i → i ≠ e.1 ∧ i ≠ e.2) ∧
      (∀ i, 2 * ((T i).card:ℝ) ≤ (k-1:ℝ)*20) ∧
      (∀ i, Poincare (partners i) (T i) 4000) ∧
      (∀ a ∈ off k, (Sparse.neighbors T a).card ≤ 21) ∧
      ∀ (K : Type) [RCLike K] (m r : ℕ), 0 < r →
        ∀ (κ ξ : ℝ), 0 ≤ κ → 0 ≤ ξ → ∀ P : ↥(off k) → Block K m m,
        (∀ x, IsProjection (P x) ∧ (P x).rank = r) →
        (∀ x y : ↥(off k), x.val.1 = y.val.1 → (x.val.2,y.val.2) ∈ T x.val.1 →
          energy (P x-P y) ≤ (r:ℝ)*κ) →
        (∀ x y : ↥(off k), x.val.swap = y.val →
          RCLike.re (P x * P y).trace ≤ (r:ℝ)*ξ) →
        (k:ℝ)*r / (1 + (k-1:ℝ) * (6*(4000*20*κ) + 3*ξ)) ≤ m := by
  obtain ⟨T, ha, hx, ht⟩ := Expanders.clusters hk
  refine ⟨T, ha, ht.endpoints, ht.count, ht.poincare, fun _ h => Sparse.port_degree hx h, ?_⟩
  intro K inst m r hr κ ξ hκ hξ P hp hi he
  exact projection_moment hk ht.constant ht.endpoints ht.count ht.poincare hr hκ hξ P hp hi he

end BoundaryDomains.Bounds
