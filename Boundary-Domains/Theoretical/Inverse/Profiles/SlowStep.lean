import Theoretical.Inverse.Profiles.ArcConcavity
import Theoretical.Inverse.Profiles.ProfileValue

/-! # The exact scalar step is increasing, nonexpansive and concave -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem slow_zero : L.slow 0 = 0 := by simp [slow,L.site_zero]

theorem slow_diff (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (h : x ≤ y) :
    0 ≤ L.slow y-L.slow x ∧ L.slow y-L.slow x ≤ y-x := by
  obtain ⟨hs,he⟩ := L.site_spec hx
  obtain ⟨hr,hf⟩ := L.site_spec hy
  have hh := L.site_mono hx hy h
  have hg := L.arc_grow hs.1 hh hr.2
  rw [he,hf] at hg
  unfold slow
  have ht := mul_le_mul_of_nonneg_right L.slope_pos.le (sub_nonneg.mpr hh)
  constructor <;> linarith [mul_le_mul_of_nonneg_left hh L.c_pos.le]

theorem slow_mono : MonotoneOn L.slow (Set.Icc 0 1) :=
  fun _ hx _ hy h => sub_nonneg.mp (L.slow_diff hx hy h).1

theorem slow_interval (hx : x ∈ Set.Icc (0:ℝ) 1) :
    L.slow x ∈ Set.Icc (0:ℝ) 1 := by
  have hh := L.slow_diff (Set.left_mem_Icc.mpr zero_le_one) hx hx.1
  rw [L.slow_zero,sub_zero,sub_zero] at hh
  exact ⟨hh.1,hh.2.trans hx.2⟩

theorem slow_concave : ConcaveOn ℝ (Set.Icc 0 1) L.slow := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy u v hu hv h
  have hz := convex_Icc (𝕜:=ℝ) (0:ℝ) 1 hx hy hu hv h
  obtain ⟨hs,he⟩ := L.site_spec hx
  obtain ⟨hr,hf⟩ := L.site_spec hy
  obtain ⟨ht,hg⟩ := L.site_spec hz
  have hh := L.arc_concave.2 hs hr hu hv h
  rw [he,hf,← hg] at hh
  have hsite := (L.arc_strict.le_iff_le ht
    (convex_Icc (𝕜:=ℝ) (0:ℝ) 1 hs hr hu hv h)).mp hh
  simp only [slow,smul_eq_mul] at hsite ⊢
  linarith [mul_le_mul_of_nonneg_left hsite L.c_pos.le]

end BoundaryDomains.Clock.Curve
