import Paper.Inverse.GraphMinimum.MeetLimit
import Paper.Inverse.ThresholdWriter.ShiftedCompiler

/-! # One finite simple graph for the minimum at every order and both limits -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem minimum_graph [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    ∃ (I : Type) (_inst : Fintype I) (J : SimpleGraph I) (K : ℕ),
      (∀ d, 0 < d → optimum .complex J.Adj (11*d) 0 =
        (K:ℝ)+min (optimum .complex G.Adj d 0) (optimum .complex H.Adj d 0)) ∧
      strict .complex J.Adj = (K:ℝ)+min (strict .complex G.Adj) (strict .complex H.Adj) ∧
      soft .complex J.Adj = (K:ℝ)+min (soft .complex G.Adj) (soft .complex H.Adj) ∧
      ∀ d, 0 < d → ∀ z, 0 ≤ z →
        (K:ℝ)+min (optimum .complex G.Adj d z) (optimum .complex H.Adj d z) ≤
          optimum .complex J.Adj (11*d) z := by
  obtain ⟨I,_,J,K,hw,he,hs,hl⟩ :=
    shifted_writer (meetList G.Adj H.Adj) (Fintype.card (V × W))
  rw [meet_best] at hs
  rw [meet_limit] at hl
  refine ⟨I,inferInstance,J,K,?_,by linarith,by linarith,?_⟩
  · intro d hd
    rw [he d hd,meet_order _ _ hd]
    ring
  · intro d hd z hz
    exact le_trans (by linarith [meet_write G.Adj H.Adj hd hz]) (hw d hd z hz)

end BoundaryDomains.Minimum
