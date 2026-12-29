import Paper.Inverse.Programs.ReturnList
import Paper.Inverse.Continuity.SharpEndpoints

/-! # Compiling the return list without a prior comparison on the target -/

noncomputable section
namespace BoundaryDomains.Program

open scoped Classical

variable {V : Type} [Fintype V]

theorem same_gap_graph (G : SimpleGraph V) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (Q : ℕ),
      (∀ d, 0 < d → optimum .complex H.Adj (11*d) 0 =
        (Q:ℝ) - Fintype.card V + optimum .complex G.Adj d 0) ∧
      strict .complex H.Adj = (Q:ℝ) - Fintype.card V + strict .complex G.Adj ∧
      soft .complex H.Adj = (Q:ℝ) - Fintype.card V + soft .complex G.Adj ∧
      soft .complex H.Adj - strict .complex H.Adj =
        soft .complex G.Adj - strict .complex G.Adj := by
  obtain ⟨p,H,he,hs,hl,hg⟩ := Compiler.compiled_endpoints (returnList G.Adj)
  obtain ⟨h₁,h₂⟩ := return_endpoints G.Adj
  rw [h₁] at hs
  rw [h₂] at hl
  rw [h₁,h₂] at hg
  refine ⟨_,inferInstance,H,Compiler.quota p (2^240),?_,by linarith,by linarith,by linarith⟩
  intro d hd
  have h := he d hd
  rw [return_strict _ G.Adj hd] at h
  linarith

end BoundaryDomains.Program
