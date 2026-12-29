import Theoretical.Inverse.ThresholdWriter.PaddedList
import Paper.Inverse.Continuity.SharpEndpoints

/-! # The eleven-axis graph writes the list without widening the window -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

open Short Compiler

theorem same_writer [Fintype J] (L : J → Expr V) :
    ∃ (I : Type) (_inst : Fintype I) (H : SimpleGraph I) (q : ℕ),
      (∀ d, 0 < d → ∀ z, 0 ≤ z → (q:ℝ) - optimum .complex H.Adj (11*d) z ≤ price .complex L d z) ∧
      (∀ d, 0 < d → (q:ℝ) - optimum .complex H.Adj (11*d) 0 = price .complex L d 0) ∧
      (q:ℝ) - strict .complex H.Adj = best .complex L 0 ∧
      (q:ℝ) - soft .complex H.Adj = limiting .complex L := by
  obtain ⟨p,hp⟩ := short_rows (reserved L)
  obtain ⟨H,he⟩ := sharp_simple p (2^240)
  have hc : 0 < factor (reserved L) * 2^107 :=
    zero_lt_one.trans_le (compiler_factor (reserved L))
  have ht : (0:ℝ) < 1/2^102 := by norm_num
  refine ⟨_,inferInstance,H,quota p (2^240),?_,?_⟩
  · intro d hd z hz
    rw [he]
    exact (sharp_price p (shorten (reserved L)) (2^240) (fun j => hp j) hd hz).trans
      (same_window L d hz)
  · have h := cost_endpoints (E:=H.Adj) (F:=.complex) (k:=11) (L:=L)
      (Q:=(quota p (2^240):ℝ)) (by decide) hc ht (by
        intro d hd z hz hu
        rw [he]
        simpa only [reserve_price] using compile_complex (reserved L) p (fun j => hp j) hd hz hu)
    exact ⟨h.1,h.2.1,h.2.2.1⟩

end BoundaryDomains.Minimum
