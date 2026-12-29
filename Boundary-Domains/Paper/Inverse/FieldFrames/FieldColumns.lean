import Theoretical.Inverse.FieldFrames.FieldScript
import Paper.Inverse.FieldFrames.FieldControl
import Paper.Inverse.Tests.GraphColumns

/-! # The same prescribed trajectory and sign projections over all four fields -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program Factor

variable (L : J → Row V) (U : V → Forms.Frame m)

theorem field_columns (hm : copies F ∣ m) (hu : ∀ v, Entries F (U v).val)
    {Z : Axes (11*m) m} (h : Orthogonal Z) (hz : ∀ i, Entries F (Z i)) :
    ∃ P : Table (Node L) (11*m), Fits F (setup L).control 0 P ∧
      (∀ j, P (Wnode L j) = plane ((L j).trailCol Z (tuple U))) ∧
      (∀ j, P (Tnode L j) = plane ((L j).signCol Z)) ∧
      ∀ b, totalRank (P ∘ (setup L).layout.label b) = 11*m := by
  have ht := all_contacts L U h
  have ha (u) := private_normalized hm (Finset.card_pos.mpr (supports_nonempty L u))
    (stack_entries L hu hz u) (ht u).1
  obtain ⟨P,hp,he,hf⟩ := control_field (setup L) (loadReader L U) (load_entries L hu)
    h hz (tracked L U Z) (fun u => (ht u).1) (fun u => (ht u).2.1) (fun u => (ht u).2.2) ha
  exact ⟨P,hp,fun j => he (Wsite L j),fun j => he (Tsite L j),hf⟩

end BoundaryDomains.Compiler
