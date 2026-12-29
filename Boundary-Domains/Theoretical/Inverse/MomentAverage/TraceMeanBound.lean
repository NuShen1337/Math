import Theoretical.Inverse.MomentAverage.SpectralMean

/-! # Bounding the distance from the orbit average to a rational trace target -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open BoundaryDomains.Moment
open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B P Q X Y V W : R} {m n : ℕ}

omit [StarOrderedRing R] [PartialOrder R] in
theorem FiniteFactor.real_one (F : FiniteFactor τ) (a : ℝ) :
    (τ (a • (1:R))).re = a := by
  have h1 : τ 1 = 1 := by simpa using F.normalized 1
  rw [← Complex.coe_smul,F.linear,h1,mul_one,Complex.ofReal_re]

theorem FiniteFactor.bracket_error (F : FiniteFactor τ) [Nontrivial R]
    {a b t ε : ℝ} (h0 : a • (1:R) ≤ X)
    (h1 : X ≤ (a+b) • (1:R)) (ht : ‖τ X - (t:ℂ)‖ ≤ ε/3) :
    IsSelfAdjoint (X - t • (1:R)) ∧ ‖X - t • (1:R)‖ ≤ b+ε/3 := by
  have hr := F.trace_mono h0
  have hu := F.trace_mono h1
  rw [F.real_one] at hr hu
  have hv := (Complex.abs_re_le_norm _).trans ht
  rw [Complex.sub_re,Complex.ofReal_re,abs_le] at hv
  have hl : algebraMap ℝ R (a-t) ≤ X - t • (1:R) := by
    rw [Algebra.algebraMap_eq_smul_one,sub_smul]
    exact sub_le_sub h0 le_rfl
  have hh : X - t • (1:R) ≤ algebraMap ℝ R (a+b-t) := by
    rw [Algebra.algebraMap_eq_smul_one,sub_smul]
    exact sub_le_sub h1 le_rfl
  have hs : IsSelfAdjoint (X - t • (1:R)) := by
    have he : X-t • (1:R) = (X-a • (1:R)) + (a-t) • (1:R) := by rw [sub_smul]; abel
    rw [he]
    exact (IsSelfAdjoint.of_nonneg (sub_nonneg.mpr h0)).add (by simp [IsSelfAdjoint,star_smul])
  refine ⟨hs,?_⟩
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum _ hs with h|h
  · have hb' := (le_algebraMap_iff_spectrum_le hs).mp hh _ h
    linarith
  · have hb' := (algebraMap_le_iff_le_spectrum hs).mp hl _ h
    linarith

theorem FiniteFactor.mean_error (F : FiniteFactor τ) [Nontrivial R]
    (hN : ∀ a, ‖a‖ = leftNorm τ a) (h : IsSelfAdjoint A)
    {ε t : ℝ} (he : 0 < ε) (ht : ‖τ A - (t:ℂ)‖ ≤ ε/3)
    (hn : 0 < n) (hb : 2 * ‖A‖ ≤ n * (ε/6)) :
    ∃ W : R, W ∈ unitary R ∧ IsSelfAdjoint (orbit n A W - t • (1:R)) ∧
      ‖orbit n A W - t • (1:R)‖ ≤ ε := by
  obtain ⟨W,a,hw,h1,h2⟩ := F.orbit_bracket hN h hn (by positivity) hb
  have hg := F.bracket_error h1 h2
    (show ‖τ (orbit n A W) - (t:ℂ)‖ ≤ ε/3 by rw [F.orbit_trace hn hw]; exact ht)
  exact ⟨W,hw,hg.1,hg.2.trans (by linarith)⟩

end BoundaryDomains.Tracial
