import Theoretical.Inverse.FieldFrames.FieldAxes
import Paper.Inverse.Readers.FullReader
import Paper.Foundations.Reader.FieldExtension

/-! # Readers and their joint layout over a coefficient field -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {R K : Type}

theorem attach_field (p : AxisPair) {Z : Axes (11*m) m} (h : Orthogonal Z)
    (hz : ∀ i, Entries F (Z i)) (U : Forms.Frame m) (hu : Entries F U.val) :
    ∃ Y : Table NewAnswer (11*m), Fits F Reader.edge 0 (combine p (spaces Z) Y) ∧
      (∀ a, Entries F (Y a)) ∧ (∀ s, output Y s = axisGraph Z p.src p.dst U.val s) ∧
      ∀ q, totalRank (combine p (spaces Z) Y ∘ Reader.block q) = 11*m := by
  obtain ⟨A,ha,hf,he⟩ := bases_entries p h hz U hu
  obtain ⟨T,ht,hw,hg,ho⟩ := reader_extend_field _ (reader_frame p h) (reader_frame_full p h)
    (fun _ => spaces_entries hz _) ha hf (h.axis_unitary p.src p.dst U) he
  refine ⟨fresh T,?_,fun a => ht.coeff (.inl (a.1.1,a.2)),ho,?_⟩
  · rw [combining p (spaces Z) T hw]
    exact ht
  · rw [combining p (spaces Z) T hw]
    exact hg

theorem fill_field_layout (D : Layout R K) (B : K → Axes (11*m) m) (h : ∀ k, Orthogonal (B k))
    (hb : ∀ k i, Entries F (B k i)) (U : R → Forms.Frame m) (hu : ∀ r, Entries F (U r).val) :
    ∃ T : Table (Site R K) (11*m), Fits F D.edge 0 T ∧
      (∀ k i, T (rail k i) = spaces (B k) i) ∧
      (∀ r s, T (port r s) =
        axisGraph (B (D.host r)) (D.pair r).src (D.pair r).dst (U r).val s) ∧
      ∀ b, totalRank (T ∘ D.label b) = 11*m := by
  choose Y hy he hs hf using fun r =>
    attach_field (D.pair r) (h (D.host r)) (hb _) (U r) (hu r)
  let X (k) := spaces (B k)
  have hi := install_fits D (X := X) (Y := Y) (fun k => (h k).clique)
    (fun r => ⟨(hy r).proj,fun _ _ _ => trivial,(hy r).edge⟩)
  refine ⟨install X Y,⟨hi.proj,?_,hi.edge⟩,fun _ _ => rfl,hs,?_⟩
  · rintro (⟨k,i⟩|⟨r,a⟩)
    · exact spaces_entries (hb k) i
    · exact he r a
  · rintro (k|⟨r,q⟩)
    · rw [D.base_score]
      exact (h k).full
    · rw [Layout.label,← Function.comp_assoc,install_reader]
      exact hf r q.1

end BoundaryDomains.Compiler
