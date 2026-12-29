import Theoretical.Bounds.Compression.Compression

/-! # Hard constraints through fixed within-group coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {V W : Type*} {m d B : ℕ}
    {r : V → ℕ} {s : W → ℕ} {η : ℝ}

theorem anchored_ortho {Z : Frames K d s} (hz : Ortho Z) (g : V → W)
    (L : ∀ v, Block K (s (g v)) (r v)) (hl : ∀ v, (L v)ᴴ * L v = 1) :
    Ortho (anchored Z g L) := by
  intro v
  rw [anchored,conjTranspose_mul, Matrix.mul_assoc,← Matrix.mul_assoc (Z (g v))ᴴ,
    hz _,Matrix.one_mul,hl]

theorem anchored_cross (Z : Frames K d s) (g : V → W)
    (L : ∀ v, Block K (s (g v)) (r v)) (e : V × V) :
    cross (anchored Z g L) e = (L e.1)ᴴ * cross Z (g e.1,g e.2) * L e.2 := by
  simp only [anchored,cross,conjTranspose_mul,Matrix.mul_assoc]

private theorem same_cross {Y : Frames K m s} {Z : Frames K d s}
    (hy : Ortho Y) (hz : Ortho Z) {i j : W} (h : i = j) :
    cross Y (i,j) = cross Z (i,j) := by
  subst j
  exact (hy i).trans (hz i).symm

theorem budget_window (heta : 0 < η) (hB : 0 < B)
    (hm : (B : ℝ)*(1+1/η) ≤ m) :
    B < m ∧ (B : ℝ)/(m-B : ℝ) ≤ η := by
  have hp : 0 < (B : ℝ) := by positivity
  rw [mul_add,mul_one,← mul_div_assoc,mul_one] at hm
  have hgt : (B : ℝ) < m := by linarith [div_pos hp heta]
  refine ⟨by exact_mod_cast hgt,(div_le_iff₀ (by linarith : 0 < (m:ℝ)-B)).mpr ?_⟩
  have hu : (B : ℝ)/η ≤ m-B := by linarith
  rw [mul_comm]
  exact (div_le_iff₀ heta).mp hu

/-- All within-group blocks remain exact, even the untested ones. The load
is charged on the full parent frames. -/
theorem hard_groups [Fintype W] {Z : Frames K d s} (hz : Ortho Z)
    (g : V → W) (L : ∀ v, Block K (s (g v)) (r v)) (hl : ∀ v, (L v)ᴴ * L v = 1)
    (S : W → Finset W) (T : Finset (W × W)) (hc : Covers S T)
    (hb : ∀ w, load s S w ≤ B) (hB : 0 < B) (heta : 0 < η)
    (hm : (B : ℝ)*(1+1/η) ≤ m) :
    ∃ Y : Frames K m r, Ortho Y ∧
      (∀ u v, g u = g v → cross Y (u,v) = cross (anchored Z g L) (u,v)) ∧
      (∀ u v, (g u,g v) ∈ T → ‖cross Y (u,v) - cross (anchored Z g L) (u,v)‖ ≤ η) := by
  obtain ⟨hgt,hw⟩ := budget_window heta hB hm
  obtain ⟨U,θ,hu,hθ⟩ := common_frames Z hz S T hc (fun v => (hb v).trans_lt hgt)
  refine ⟨anchored U g L, anchored_ortho hu g L hl, ?_, ?_⟩
  · intro u v huv
    rw [anchored_cross,anchored_cross,same_cross hu hz huv]
  · intro u v huv
    obtain ⟨h₁,h₂,hc'⟩ := hθ (g u,g v) huv
    have ht : 1-η ≤ θ (g u,g v) := (sub_le_sub_left hw 1).trans
      ((radialFloor_uniform (hb _) (hb _) hgt).trans h₁)
    apply radial_error _ ht h₂ (cross_contracts (anchored_ortho hz g L hl) _)
    rw [anchored_cross,anchored_cross,hc',Matrix.mul_smul,Matrix.smul_mul]

/-- Adding orthogonal color coordinates corrects a two-sided squared-length
error to the one-sided metric convention. -/
theorem one_sided_length {x y δ : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ η)
    (hδ : 2*δ ≤ η) (h : |(y^2-δ) - x^2| ≤ δ) :
    x ≤ y ∧ y ≤ (1+η)*x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  constructor
  · nlinarith
  · have hp : (1+η)*x ≥ 0 := mul_nonneg (by linarith) (by linarith)
    apply le_of_sq_le_sq _ hp
    have hxx : 1 ≤ x^2 := by nlinarith
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right hxx he,mul_nonneg (sq_nonneg η) (sq_nonneg x)]

end BoundaryDomains.Bounds
