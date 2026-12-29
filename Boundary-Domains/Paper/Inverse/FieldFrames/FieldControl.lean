import Theoretical.Inverse.FieldFrames.CanonicalBases
import Paper.Inverse.FieldFrames.FieldLayout
import Paper.Inverse.Tests.PrivateFrames

/-! # Assembling a common layout with field-valued private frames -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {R K : Type}

theorem assigned_entries {U : R → Forms.Frame m} (h : ∀ r, Entries F (U r).val)
    (a : Hold R K) : Entries F (assignReaders U a).val := by
  cases a
  · exact h _
  · exact Entries.one F

theorem control_field (S : Tests R K) (U : R → Forms.Frame m)
    (hu : ∀ r, Entries F (U r).val) {Z : Axes (11*m) m}
    (h : Orthogonal Z) (hf : ∀ i, Entries F (Z i))
    (Y : K → Block ℂ (11*m) m) (hy : ∀ u, (Y u)ᴴ * Y u = 1)
    (hs : ∀ u i, i ∉ S.support u → spaces Z i * Y u = 0)
    (he : ∀ u, ∀ w ∈ S.ports u, onAxes S U Z w.1 w.2 * Y u = 0)
    (hp : ∀ u, ∃ A : Axes (11*m) m, Orthogonal A ∧ (∀ i, Entries F (A i)) ∧
      spaces A 0 = plane (Y u)) :
    ∃ P : Table (Control R K) (11*m), Fits F S.control 0 P ∧
      (∀ u, P (testSite u) = plane (Y u)) ∧
      ∀ b, totalRank (P ∘ S.layout.label b) = 11*m := by
  choose A ha hb hz using hp
  let B : Option K → Axes (11*m) m := fun k => k.elim Z A
  have ho : ∀ k, Orthogonal (B k) := by
    rintro (_|u)
    · exact h
    · exact ha u
  have hd : ∀ k i, Entries F (B k i) := by
    rintro (_|u)
    · exact hf
    · exact hb u
  obtain ⟨P,hw,hr,ht,hg⟩ := fill_field_layout S.layout B ho hd (assignReaders U)
    (assigned_entries hu)
  have hv (u) : P (testSite u) = plane (Y u) := by
    rw [testSite,hr]
    exact hz u
  have hc := test_edges S U Z Y hy hs he (P := P)
    ⟨hw.proj,fun _ _ _ => trivial,hw.edge⟩ (hr none) (fun r => ht (.inl r)) hv
  exact ⟨P,⟨hc.proj,hw.coeff,hc.edge⟩,hv,hg⟩

end BoundaryDomains.Compiler
