import Theoretical.Inverse.MomentAverage.ChainMean
import Theoretical.Inverse.MomentAverage.StepProjection
import Theoretical.Inverse.Amplification.MatrixReadings

/-! # A scalar interval of width twice the mesh, with the original trace -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open BoundaryDomains.Moment
open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B P Q X Y V W : R} {m n : ℕ}

theorem FiniteFactor.orbit_bracket (F : FiniteFactor τ) [Nontrivial R]
    (hN : ∀ a, ‖a‖ = leftNorm τ a) (h : IsSelfAdjoint A)
    (hn : 0 < n) {δ : ℝ} (hd : 0 ≤ δ) (hb : 2 * ‖A‖ ≤ n * δ) :
    ∃ (W : R) (a : ℝ), W ∈ unitary R ∧
      a • (1:R) ≤ orbit n A W ∧ orbit n A W ≤ (a+2*δ) • (1:R) := by
  obtain ⟨P,hp,hc,hlo,hhi⟩ := F.step_projection hN h hd hb
  obtain ⟨W,a,hw,h1,h2⟩ := F.chain_mean hn hp hc
  have l := orbit_mono n W hlo
  have u := orbit_mono n W hhi
  simp only [orbit_scale,orbit_add,orbit_unit hn hw] at l u
  have low := (smul_le_smul_of_nonneg_left h1 hd).trans u
  have high := l.trans (smul_le_smul_of_nonneg_left h2 hd)
  rw [smul_smul] at low high
  refine ⟨W,δ*a-δ-‖A‖,hw,?_,?_⟩
  · rwa [sub_smul,sub_smul,sub_le_iff_le_add,sub_le_iff_le_add]
  rw [show δ*a-δ-‖A‖+2*δ = δ*(a+1)-‖A‖ by ring,sub_smul,le_sub_iff_add_le]
  exact high

omit [StarOrderedRing R] [PartialOrder R] in
theorem FiniteFactor.orbit_trace (F : FiniteFactor τ)
    (hn : 0 < n) (hw : W ∈ unitary R) (A : R) : τ (orbit n A W) = τ A := by
  have hs (j : ℕ) : τ (W^j * A * (star W)^j) = τ A := by
    have hx : star (W^j) * W^j = 1 := (pow_mem hw j).1
    rw [← star_pow,F.cyclic,← mul_assoc,hx,one_mul]
  simp only [orbit,F.linear,F.sum_trace,hs,sum_const,card_range,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ (show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne'),one_mul]

end BoundaryDomains.Tracial
