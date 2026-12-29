import Statement.Bounds.Binary.TreeData

/-! # An information cell and its two children -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}

theorem mem_cell : y ∈ cell S x ↔ agree S x y := by
  simp [cell]

theorem cell_self (S : Finset A) (x : Word A) : x ∈ cell S x := by
  exact mem_cell.mpr fun _ _ => rfl

theorem cell_symm : y ∈ cell S x ↔ x ∈ cell S y := by
  simp only [mem_cell,agree,eq_comm]

theorem cell_eq (h : agree S x y) : cell S x = cell S y := by
  ext z
  rw [mem_cell,mem_cell]
  exact ⟨fun H i hi => (h i hi).symm.trans (H i hi),
    fun H i hi => (h i hi).trans (H i hi)⟩

theorem positive_size (hw : ∀ z, 0 < w z) (S : Finset A) (x : Word A) :
    0 < size w S x := by
  exact sum_pos (fun z _ => hw z) ⟨x,cell_self S x⟩

theorem positive_mass (hw : ∀ z, 0 < w z) : 0 < mass w := by
  exact sum_pos (fun z _ => hw z) univ_nonempty

theorem mem_past : b ∈ past a ↔ idx b < idx a := by simp [past]

theorem side_nonempty (a : A) (x : Word A) (i : Bool) : (side a x i).Nonempty := by
  refine ⟨Function.update x a i,mem_filter.mpr ⟨mem_cell.mpr ?_,Function.update_self ..⟩⟩
  intro j hj
  exact (Function.update_of_ne (show j ≠ a from fun h => by
    rw [mem_past,h] at hj; exact hj.false) i x).symm

theorem positive_side (hw : ∀ z, 0 < w z) (a : A) (x : Word A) (i : Bool) :
    0 < ∑ y ∈ side a x i, w y :=
  sum_pos (fun z _ => hw z) (side_nonempty a x i)

theorem positive_share (hw : ∀ z, 0 < w z) (a : A) (x : Word A) (i : Bool) :
    0 < share w a x i := by
  exact div_pos (positive_side hw a x i) (positive_size hw _ x)

theorem side_sum (a : A) (x : Word A) (f : Word A → ℝ) :
    (∑ y ∈ side a x true, f y) + (∑ y ∈ side a x false, f y) = ∑ y ∈ cell (past a) x, f y := by
  simpa only [side,Bool.not_eq_true] using
    sum_filter_add_sum_filter_not (cell (past a) x) (fun y => y a = true) f

theorem share_sum (hw : ∀ z, 0 < w z) (a : A) (x : Word A) :
    share w a x true + share w a x false = 1 := by
  rw [share,share,← add_div,side_sum]
  exact div_self (positive_size hw _ x).ne'

end BoundaryDomains.Bounds.Local
