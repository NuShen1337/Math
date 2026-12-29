import Theoretical.Inverse.FieldCounts.FieldRepeat
import Paper.Inverse.FieldCounts.FieldWitness
import Paper.Inverse.SharedScore.GlobalWitness

/-! # Both weighted graphs realize the short-list cost after a single amplification -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Program Factor

variable [Fintype V] [Fintype J]

theorem global_field_write (L : J → Row V) (f : J → Expr V)
    (h : ∀ j, ∀ Y : Table V (m * copies F), (L j).value Y = eval Y (f j))
    (hm : 0 < m) :
    (globalQuota L : ℝ) - optimum F (globalEdge L) (11*(m * copies F)) 0 ≤ price F f m 0 := by
  obtain ⟨Y,hy,he⟩ := field_numerator L f h hm (copies_pos F) F
  obtain ⟨P,X,hp,hf,hr⟩ := field_witness L (dvd_mul_left _ _) hy
  have hh := global_full L (fun j => ((L j).value Y).rank) hr hf
  rw [← he]
  exact field_score (copy_fits hp (globalName L)) (Nat.mul_pos hm (copies_pos F)) hh

omit [Fintype V] in
theorem sharp_field_write (L : J → Row V) (B : ℕ) (f : J → Expr V)
    (h : ∀ j, ∀ Y : Table V (m * copies F), (L j).value Y = eval Y (f j))
    (hm : 0 < m) :
    (quota L B : ℝ) - optimum F (sharpGraph L B) (11*(m * copies F)) 0 ≤ price F f m 0 := by
  obtain ⟨Y,hy,he⟩ := field_numerator L f h hm (copies_pos F) F
  obtain ⟨P,X,hp,hf,hr⟩ := field_witness L (dvd_mul_left _ _) hy
  have hh := sharp_count L B (fun j => ((L j).value Y).rank) hr hf
  rw [← he]
  exact field_score (copy_fits hp (sharpName L B)) (Nat.mul_pos hm (copies_pos F)) hh

end BoundaryDomains.Compiler
