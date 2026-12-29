import Paper.Inverse.ThresholdWriter.FreeQuota

/-! # The shifted reward graph at every positive order and tolerance -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

open Clip

theorem shifted_writer [Fintype J] (L : J → Expr V) (n : ℕ) :
    ∃ (I : Type) (_inst : Fintype I) (H : SimpleGraph I) (q : ℕ),
      (∀ d, 0 < d → ∀ z, 0 ≤ z → (q:ℝ) + n - price .complex L d z ≤ optimum .complex H.Adj (11*d) z) ∧
      (∀ d, 0 < d → optimum .complex H.Adj (11*d) 0 = (q:ℝ) + n - price .complex L d 0) ∧
      strict .complex H.Adj = (q:ℝ) + n - best .complex L 0 ∧
      soft .complex H.Adj = (q:ℝ) + n - limiting .complex L := by
  obtain ⟨I,_,H,q,hw,he,hs,hv⟩ := same_writer L
  obtain ⟨ha,hb⟩ := extra_endpoints H n
  refine ⟨_,inferInstance,H ⊕g isolated n,q,?_,?_,by linarith,by linarith⟩
  · intro d hd z hz
    rw [extra_vertices H n (by positivity) hz]
    linarith [hw d hd z hz]
  · intro d hd
    rw [extra_vertices H n (by positivity) le_rfl]
    linarith [he d hd]

end BoundaryDomains.Minimum
