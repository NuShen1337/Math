import Theoretical.Inverse.FieldBalance.FieldPartition
import Theoretical.Inverse.Balance.SplitSpace

/-! # Trimming and filling a frame over the complex numbers -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem fill_axes {T : Table Axis (11*m)} (h : Clique T) (hr : ∀ i, (T i).rank ≤ m) :
    ∃ S : Table Axis (11*m), Clique S ∧ (∀ i, S i * T i = T i) ∧ ∀ i, (S i).rank = m := by
  obtain ⟨S,hs,_,he,hr⟩ := fill_field_axes (F := .complex) h (fun _ _ _ => trivial) hr
  exact ⟨S,hs,he,hr⟩

theorem trim_axes {T : Table Axis d} (h : Clique T) (m : ℕ) :
    ∃ A : Table Axis d, Clique A ∧ (∀ i, T i * A i = A i) ∧
      ∀ i, (A i).rank = min m (T i).rank := by
  obtain ⟨A,ha,_,he,hr⟩ := trim_field_axes (F := .complex) h (fun _ _ _ => trivial) m
  exact ⟨A,ha,he,hr⟩

end BoundaryDomains.Compiler
