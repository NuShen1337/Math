import Theoretical.Foundations.Costs.SupportBasis
import Theoretical.Bounds.Compression.Anchors
import Statement.Bounds.Geometry.FrameData

/-! # Recovering coordinates from the original columns -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix Module
open scoped Matrix Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {V W : Type*} {m d a b : ℕ} {r : V → ℕ} {η : ℝ}

/-- Any norm, even a seminorm, gives the same relative error estimate.
Only absolute homogeneity and nonnegativity are used. -/
theorem radial_relative {A B : Block K a b} {t : ℝ} (he : B = t • A)
    (ht : 1-η ≤ t) (hu : t ≤ 1)
    (N : Block K a b → ℝ) (hn : ∀ D, 0 ≤ N D)
    (hs : ∀ (c : ℝ) (D), N (c • D) = |c| * N D) :
    N (B - A) ≤ η * N A := by
  have eq : t • A - A = (t-1) • A := by rw [sub_smul,one_smul]
  rw [he,eq,hs,abs_of_nonpos (by linarith : t-1 ≤ 0)]
  exact mul_le_mul_of_nonneg_right (by linarith) (hn A)

/-- Choose one basis for each joint span. No independence assumption
between the frames in the same group is needed. -/
theorem group_coordinates (X : Frames K d r) (g : V → W) :
    ∃ (Z : Frames K d (groupRank X g)) (L : ∀ v, Block K (groupRank X g (g v)) (r v)),
      Ortho Z ∧ anchored Z g L = X := by
  choose Z hz _hm hZ using fun w => subspace_columns (groupSpan X g w)
  have hcol (v : V) (i : Fin (r v)) :
      WithLp.toLp 2 ((X v).col i) ∈ groupSpan X g (g v) :=
    Submodule.subset_span ⟨v,rfl,i,rfl⟩
  choose c hc using fun v i => hZ (g v) _ (hcol v i)
  refine ⟨Z,fun v => Matrix.of fun i j => c v j i,hz,?_⟩
  funext v
  ext i j
  exact congrFun (hc v j) i

end BoundaryDomains.Bounds
