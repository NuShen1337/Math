import Theoretical.Bounds.Labels.LabelDistances
import Theoretical.Bounds.Labels.RescaleChart

/-! # All nominal squared distances, including untested pairs, obey the aspect bound -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

variable {ζ Φ : ℝ} {c : V → Fin χ} {a : Fin (B+1) → Space B} {t : V → Bool → Space B}

theorem Labels.all_pairs (h : Labels c u a t) (hz : 0 < ζ) (hΦ : ζ ≤ min 1 (Φ^2-1)/8)
    (ha : α^2 = (1+ζ)/2) (hα : 0 < α) (hb : b^2 = ζ/4) (hu : u = b^2/(1+ζ))
    (hB : (1+ζ)/ζ ≤ (B:ℝ)) {g : V → Space d} (hg : ∀ v, ‖g v‖ = 1) :
    (∀ j k, j ≠ k → ‖α • a j - α • a k‖^2 ∈ Set.Icc (1:ℝ) (Φ^2)) ∧
    (∀ j v i, ‖α • a j - α • t v i‖^2 + b^2 ∈ Set.Icc (1:ℝ) (Φ^2)) ∧
    ∀ v w i j, (v,i) ≠ (w,j) → ‖α • t v i - α • t w j‖^2 +
      2*b^2*(1-sign i*sign j*⟪g v,g w⟫_ℝ) ∈ Set.Icc (1:ℝ) (Φ^2) := by
  have hh {x : ℝ} (he : 1 ≤ x ∧ x ≤ 1+3*ζ) : x ∈ Set.Icc (1:ℝ) (Φ^2) :=
    ⟨he.1,he.2.trans (aspect_bound hz hΦ)⟩
  refine ⟨?_,?_,?_⟩
  · intro j k hj
    rw [(h.scale_simplex hα).2.2.1 j k hj,ha,show 2*((1+ζ)/2) = 1+ζ by ring]
    exact hh (simplex_size h.dimension hz hB)
  · exact fun j v i => hh (label_interval hz ha hb hu (h.unit j) (h.norm v i)
      (h.overlap j v i) (sq_nonneg b) (by nlinarith [sq_nonneg b]))
  intro v w i j hne
  have he := term_interval (hg v) (hg w) b i j
  exact hh (label_interval hz ha hb hu (h.norm v i) (h.norm w j)
    (h.separated v w i j hne) he.1 he.2)

end BoundaryDomains.Bounds.Anchor
