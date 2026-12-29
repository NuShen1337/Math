import Theoretical.Inverse.ThresholdWriter.PaddedTerms

/-! # Shortening every equation at the original tolerance -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

open Short

theorem reserved_write (L : J → Expr V) (j : J) {X : Table V d}
    (hx : Feasible .complex X) (ht : 0 ≤ t) :
    ∃ Y : Table (equations (reserved L) j).Aux d, Feasible .complex Y ∧
      (equations (reserved L) j).charge X Y t ≤ badCount (eval X (L j)) t := by
  obtain ⟨Y,hy,h⟩ := equation_build (terms (reserve (L j))) hx ht
  rw [terms_value,reserve_value] at h
  have he := mul_le_of_le_one_left ht (reserve_bound (L j))
  exact ⟨Y,hy,(defects_mono _ _ (mul_nonneg (buildPrice_pos _).le ht) he).trans h⟩

theorem reserved_extension [Fintype J] (L : J → Expr V) {X : Table V d}
    (hx : Feasible .complex X) (ht : 0 ≤ t) :
    ∃ Z : Table (Wires (reserved L)) d, Feasible .complex Z ∧
      numerator (shorten (reserved L)) t Z ≤ numerator L t X := by
  choose Y hy he using fun j => reserved_write L j hx ht
  refine ⟨joined X (together Y),joined_feasible hx (together_feasible hy),?_⟩
  rw [short_total _ _ _ ht]
  exact Finset.sum_le_sum fun j _ => he j

end BoundaryDomains.Minimum
