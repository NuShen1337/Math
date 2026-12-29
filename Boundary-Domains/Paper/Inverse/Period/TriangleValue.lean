import Paper.Inverse.Period.FullReaders
import Theoretical.Foundations.Similarity.TriangleCompression

/-! # The exact compression identity on every reference triangle -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

theorem triangle_corner (h : Fits F (setup L).control 0 P)
    (hf : ∀ b, totalRank (P ∘ (setup L).layout.label b) = d)
    (u : Triangle) (r : Ref) (hr : r ∈ u.refs) :
    let W := P (testSite (.inl u))
    W*P (mainAxis r.val.2)*W = W*P (mainAxis r.val.1)*W := by
  let v : Core L := .inl r
  have h₀ := layout_fits h
  obtain ⟨U,hu,_,he⟩ := Layout.read_field h₀ hf (.inl v)
  have ho := (Layout.complete_frame h₀ hf none).1.orth _ _ r.property.ne
  have ha : (v,true) ∈ (setup L).ports (.inl u) :=
    Finset.mem_image.mpr ⟨r,hr,rfl⟩
  have hp := h.edge (mainPort v true) (testSite (.inl u))
    (Or.inr ⟨.inl u,rfl,Or.inr ⟨(v,true),ha,rfl⟩⟩)
  apply hu.corner_eq ho (h.proj _)
  rw [← he]
  exact norm_le_zero_iff.mp hp

theorem triangle_third (h : Fits F (setup L).control 0 P)
    (hf : ∀ b, totalRank (P ∘ (setup L).layout.label b) = d)
    (u : Triangle) :
    let W := P (testSite (.inl u))
    (3:ℂ) • (W*P (mainAxis 0)*W) = W := by
  have h₀ := (Layout.complete_frame (layout_fits h) hf none).2
  have ha : u.first ≠ 0 := u.property
  have hb : u.second ≠ 0 := (lt_trans (Fin.pos_of_ne_zero ha) u.val.property).ne'
  have hc : u.first ≠ u.second := u.val.property.ne
  have hn : u.support.card = 3 := by simp [Triangle.support,ha.symm,hb.symm,hc]
  refine three_axes (T := fun i => P (mainAxis i)) h₀ (h.proj _) u.support hn ?_ ?_
  · intro i hi
    simp only [Triangle.support,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · rfl
    · exact triangle_corner h hf u u.rootA (by simp [Triangle.refs])
    · exact triangle_corner h hf u u.rootB (by simp [Triangle.refs])
  · intro i hi
    exact norm_le_zero_iff.mp (h.edge _ _
      (Or.inr ⟨.inl u,rfl,Or.inl ⟨i,hi,rfl⟩⟩))

end BoundaryDomains.Compiler
