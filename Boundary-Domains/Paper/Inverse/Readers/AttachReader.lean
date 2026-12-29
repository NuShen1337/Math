import Theoretical.Inverse.Axes.LayoutSlot
import Theoretical.Inverse.Axes.LayoutOrder
import Paper.Foundations.Reader.ReaderTables
import Theoretical.Inverse.Axes.AxisStack

/-! # Adding twenty new answers to an existing frame -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem reader_frame (p : AxisPair) (h : Orthogonal Z) :
    Clique (spaces Z ∘ p.place) := by
  exact ⟨fun i => h.clique.proj _,fun _ _ hn => h.clique.orth _ _
    ((place_injective p).ne hn)⟩

theorem reader_frame_full (p : AxisPair) {Z : Axes (11*m) m} (h : Orthogonal Z) :
    totalRank (spaces Z ∘ p.place) = 11*m := by
  exact (Equiv.sum_comp (Equiv.ofBijective p.place (place_bijective p))
    (fun i => (spaces Z i).rank)).trans h.full

theorem attach_reader (p : AxisPair) {Z : Axes (11*m) m} (h : Orthogonal Z)
    (U : Forms.Frame m) :
    ∃ Y : Table NewAnswer (11*m), Fits .complex Reader.edge 0 (combine p (spaces Z) Y) ∧
      (∀ s, output Y s = axisGraph Z p.src p.dst U.val s) ∧
      ∀ q, totalRank (combine p (spaces Z) Y ∘ Reader.block q) = 11*m := by
  obtain ⟨T,ht,he,hf,ho⟩ := reader_extend _ (reader_frame p h) (reader_frame_full p h)
    (m := m) (fun a => h.space_rank _) (h.axis_unitary p.src p.dst U)
  refine ⟨fresh T,?_,ho,?_⟩
  · rw [combining p (spaces Z) T he]
    exact ht
  · rw [combining p (spaces Z) T he]
    exact hf

end BoundaryDomains.Compiler
