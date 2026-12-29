import Theoretical.Bounds.SixCounts.SixTargets
import Paper.Bounds.Frames.ExactFrames
import Paper.Bounds.SerialBounds.SixPorts

/-! # The six-port constraint count and the smaller exact dimension -/

noncomputable section
namespace BoundaryDomains.Bounds.Sparse

open Matrix Finset Module
open scoped Matrix Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {r d m : ℕ}

theorem six_minimum (K : Type) [RCLike K] (hr : 0 < r) :
    IsLeast {m | ∃ Y : Frames K m (fun _ : SixPort => r), Ortho Y ∧
      ∀ e ∈ sixEdges, cross Y e = cross (sixFrame K r) e} (3*r) := by
  refine ⟨⟨sixFrame K r,six_input K r,fun _ _ => rfl⟩,?_⟩
  rintro m ⟨Y,hy,he⟩
  apply (six_ports K hr).2.2.2
  refine ⟨readSix Y,?_,six_hard he,six_soft he⟩
  intro i j hij
  simpa [readSix,hij] using hy (portAt i j hij)

theorem six_floor {m r : ℕ} (h : m^2 ≤ 18*r^2) :
    m ≤ ⌊Real.sqrt 18 * r⌋₊ := by
  apply Nat.le_floor
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  exact_mod_cast h

theorem six_strict_slack (hr : 0 < r) : 3*r < ⌊Real.sqrt 18 * r⌋₊ := by
  have h : (4*r)^2 ≤ 18*r^2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  exact lt_of_lt_of_le (by omega) (six_floor h)

theorem six_count_bound (hr : 0 < r) :
    Fintype.card SixPort = 6 ∧ sixEdges.card = 6 ∧
    finrank ℝ ((SixPort → Block ℝ r r) × (↥sixEdges → Block ℂ r r)) = 18*r^2 ∧
    (∃ (m : ℕ) (Y : Frames ℂ m (fun _ : SixPort => r)), Ortho Y ∧
      (∀ e ∈ sixEdges, cross Y e = cross (sixFrame ℂ r) e) ∧
      m^2 ≤ 18*r^2 ∧ m ≤ ⌊Real.sqrt 18 * r⌋₊) ∧
    IsLeast {m | ∃ Y : Frames ℂ m (fun _ : SixPort => r), Ortho Y ∧
      ∀ e ∈ sixEdges, cross Y e = cross (sixFrame ℂ r) e} (3*r) ∧
    3*r < ⌊Real.sqrt 18 * r⌋₊ := by
  obtain ⟨m,Y,hy,he,hm⟩ :=
    Reduction.complex_frames sixEdges (sixFrame ℂ r) (six_input ℂ r)
  have h : m^2 ≤ 18*r^2 := hm.trans_eq (six_equations r)
  exact ⟨by decide,six_edge_count,six_affine_size r,⟨m,Y,hy,he,h,six_floor h⟩,
    six_minimum ℂ hr,six_strict_slack hr⟩

end BoundaryDomains.Bounds.Sparse
