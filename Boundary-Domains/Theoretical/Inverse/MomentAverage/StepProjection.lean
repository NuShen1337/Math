import Theoretical.Inverse.MomentAverage.SpectralBands

/-! # A finite decreasing spectral chain approximates a self-adjoint element in order -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B P Q X Y V W : R} {m n : ℕ}

theorem FiniteFactor.step_projection (F : FiniteFactor τ) [Nontrivial R]
    (hN : ∀ a, ‖a‖ = leftNorm τ a) (h : IsSelfAdjoint A)
    {δ : ℝ} (hd : 0 ≤ δ) (hb : 2 * ‖A‖ ≤ n * δ) :
    ∃ P : ℕ → R, (∀ i, IsStarProjection (P i)) ∧ Antitone P ∧
      A + ‖A‖ • (1:R) ≤ δ • ∑ i ∈ range n, P i ∧
      δ • ∑ i ∈ range n, P i ≤ A + ‖A‖ • (1:R) + δ • (1:R) := by
  choose P hp hx hk using fun i => F.positive_support hN (rampCut_pos A δ i)
  let X := rampCut A δ
  have he (i : ℕ) :
      P (i+1) ≤ P i ∧ δ • P (i+1) ≤ X i - X (i+1) ∧ X i - X (i+1) ≤ δ • P i := by
    obtain ⟨h1,h2,h3⟩ := rampCut_step h hd i
    exact F.ramp_order (hp i) (hp (i+1)) (hx i) (hk (i+1)) (rampCut_pos _ _ _) h1 h2 h3
  have hs : ∑ i ∈ range n, (X i - X (i+1)) = A + ‖A‖ • (1:R) := by
    rw [sum_range_sub',show X 0 = _ from rampCut_first h δ,
      show X n = 0 from rampCut_last hb,sub_zero]
  refine ⟨P,hp,antitone_nat_of_succ_le (fun i => (he i).1),?_,?_⟩
  · rw [← hs,smul_sum]
    exact sum_le_sum fun i _ => (he i).2.2
  have hi : δ • ∑ i ∈ range n, P (i+1) ≤ A + ‖A‖ • (1:R) := by
    rw [← hs,smul_sum]
    exact sum_le_sum fun i _ => (he i).2.1
  have hg : (∑ i ∈ range n, P i) - (∑ i ∈ range n, P (i+1)) ≤ 1 := by
    rw [← sum_sub_distrib,sum_range_sub']
    exact (sub_le_self _ (hp n).nonneg).trans (hp 0).le_one
  rw [add_comm (A + _),← sub_le_iff_le_add]
  exact (sub_le_sub_left hi _).trans (by
    rw [← smul_sub]
    exact smul_le_smul_of_nonneg_left hg hd)

end BoundaryDomains.Tracial
