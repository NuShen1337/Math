import Theoretical.Inverse.TestGraphs.Zeros
import Paper.Inverse.Readers.FullReader

/-! # Realizing the entire control graph with arbitrary prescribed tests -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {R K : Type} {S : Tests R K} {U : R → Forms.Frame m}

theorem test_edges (S : Tests R K) (U : R → Forms.Frame m) (Z : Axes d m)
    (Y : K → Block ℂ d m) (hy : ∀ u, (Y u)ᴴ * Y u = 1)
    (hs : ∀ u i, i ∉ S.support u → spaces Z i * Y u = 0)
    (he : ∀ u, ∀ w ∈ S.ports u, onAxes S U Z w.1 w.2 * Y u = 0)
    {P : Table (Control R K) d} (hp : Fits .complex S.layout.edge 0 P)
    (ha : ∀ i, P (mainAxis i) = spaces Z i)
    (hr : ∀ r s, P (mainPort r s) = onAxes S U Z r s)
    (ht : ∀ u, P (testSite u) = plane (Y u)) : Fits .complex S.control 0 P := by
  refine ⟨hp.proj,hp.coeff,?_⟩
  rintro a b (hab|⟨u,rfl,h⟩)
  · exact hp.edge a b hab
  · apply norm_le_zero_iff.mpr
    rw [ht,on_plane _ (hy u)]
    rcases h with ⟨i,hi,rfl⟩|⟨w,hw,rfl⟩
    · rw [ha,hs u i hi]
    · rw [hr,he u w hw]

theorem fill_control (S : Tests R K) (U : R → Forms.Frame m) {Z : Axes (11*m) m}
    (h : Orthogonal Z) (Y : K → Block ℂ (11*m) m) (hy : ∀ u, (Y u)ᴴ * Y u = 1)
    (hs : ∀ u i, i ∉ S.support u → spaces Z i * Y u = 0)
    (he : ∀ u, ∀ w ∈ S.ports u, onAxes S U Z w.1 w.2 * Y u = 0) :
    ∃ P : Table (Control R K) (11*m), Fits .complex S.control 0 P ∧
      (∀ u, P (testSite u) = plane (Y u)) ∧
      ∀ b, totalRank (P ∘ S.layout.label b) = 11*m := by
  choose A ha hz using fun u => private_frame (hy u)
  let B : Option K → Axes (11*m) m := fun k => k.elim Z A
  have hb : ∀ k, Orthogonal (B k) := by
    rintro (_|u)
    · exact h
    · exact ha u
  obtain ⟨P,hp,hw,hr,hf⟩ := fill_layout S.layout B hb (assignReaders U)
  have ht (u) : P (testSite u) = plane (Y u) := by
    rw [testSite,hw]
    change plane (A u 0) = _
    rw [hz]
  exact ⟨P,test_edges S U Z Y hy hs he hp (hw none) (fun r => hr (.inl r)) ht,ht,hf⟩

end BoundaryDomains.Compiler
