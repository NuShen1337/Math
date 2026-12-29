import Theoretical.Inverse.SharedReader.SignedOutputs

/-! # Repair at the two exposed vertices of a reader -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

variable {g : Board R} {K : R}

theorem Panel.repair [Algebra ℂ R] (h : Panel D δ K g)
    (hp : IsStarProjection P) (hq : IsStarProjection Q) (he : D.tr P=D.tr Q)
    (ha : D.Close x (first g) P) (hb : D.Close x (second g) Q) (hx : 0 ≤ x) :
    ∃ U, Between P Q U ∧
      ∀ s, D.Close (390*(δ+x)) (g .c₂ (false,s)) (port P Q U s) := by
  have hf := h.mono (le_add_of_nonneg_right hx)
  have hm := ha.weak (le_add_of_nonneg_left h.nonneg)
  have hn := hb.weak (le_add_of_nonneg_left h.nonneg)
  obtain ⟨U,hu,ht⟩ := hf.complete_map hp hq he hm hn
  refine ⟨U,hu,fun s => ?_⟩
  have hg := ((hf.close_pair.trans (hm.add hn)).add ((hf.offdiag ht).signed_eq s)).scale (2:ℂ)⁻¹
  rw [← hf.double_output,← two_smul ℂ (g .c₂ (false,s)),inv_smul_smul₀ (by norm_num : (2:ℂ)≠0)] at hg
  exact hg.weak (by linarith)

end BoundaryDomains.Free
