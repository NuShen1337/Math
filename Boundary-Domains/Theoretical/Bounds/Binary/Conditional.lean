import Theoretical.Bounds.Binary.CellMass

/-! # Conditioning and the tower identity for a finite partition -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}

theorem tower (hw : ∀ z, 0 < w z) (S : Finset A) (f : Word A → ℝ) :
    moment w (average w S f) = moment w f := by
  let g := fun (x y : Word A) => if y ∈ cell S x then
    w x * (w y*f y) / size w S x else 0
  have h₁ (x : Word A) : w x * average w S f x = ∑ y, g x y := by
    unfold g average
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,← mul_div_assoc,Finset.mul_sum,
      Finset.sum_div]
  have h₂ (y : Word A) : (∑ x, g x y) = w y*f y := by
    have he (x : Word A) : g x y = if x ∈ cell S y then
        w x * (w y*f y) / size w S y else 0 := by
      unfold g
      by_cases h : y ∈ cell S x
      · rw [ite_eq_left h,ite_eq_left (cell_symm.mp h),size,size,cell_eq (mem_cell.mp h)]
      rw [ite_eq_right h,ite_eq_right (mt cell_symm.mpr h)]
    simp only [he]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,← Finset.sum_div,← Finset.sum_mul]
    change size w S y * (w y*f y) / size w S y = _
    exact mul_div_cancel_left₀ _ (positive_size hw _ _).ne'
  unfold moment
  simp only [h₁]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => h₂ y

theorem average_known {f : Word A → ℝ} (hw : ∀ z, 0 < w z) (h : known S f) :
    average w S f = f := by
  funext x
  unfold average
  rw [Finset.sum_congr rfl (g:=fun y => w y*f x)
    (fun y hy => by rw [h y x (mem_cell.mp (cell_symm.mp hy))]),← Finset.sum_mul]
  exact mul_div_cancel_left₀ _ (positive_size hw _ _).ne'

theorem average_side {f : Word A → ℝ} (a : A) (x : Word A) (c : Bool → ℝ)
    (h : ∀ y ∈ cell (past a) x, f y = c (y a)) :
    average w (past a) f x = share w a x true*c true + share w a x false*c false := by
  have he (i : Bool) : (∑ y ∈ side a x i, w y*f y) = (∑ y ∈ side a x i, w y)*c i := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy => by
      obtain ⟨hy,hv⟩ := mem_filter.mp hy
      rw [h y hy,hv]
  unfold average share
  rw [← side_sum a x (fun y => w y*f y),he,he,add_div,div_mul_eq_mul_div,div_mul_eq_mul_div]

end BoundaryDomains.Bounds.Local
