import Theoretical.Bounds.Binary.ParentWeights

/-! # Fair bits have zero conditional mean -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}

theorem equal_sides (a : A) (x : Word A) :
    (side a x true).card = (side a x false).card := by
  let g (y : Word A) := Function.update y a (!y a)
  have h (y : Word A) (i : Bool) (hy : y ∈ side a x i) : g y ∈ side a x (!i) := by
    obtain ⟨hy,hv⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_cell.mpr ?_,by simp [g,hv]⟩
    intro b hb
    have hba : b ≠ a := by
      rintro rfl
      exact lt_irrefl _ (mem_past.mp hb)
    unfold g
    rw [Function.update_of_ne hba]
    exact mem_cell.mp hy b hb
  have he (y : Word A) : g (g y) = y := by simp [g]
  exact Finset.card_bij' (fun y _ => g y) (fun y _ => g y)
    (fun y hy => h y true hy) (fun y hy => h y false hy) (fun y _ => he y) (fun y _ => he y)

theorem fair_bias (a : A) (x : Word A) : bias (fun _ => 1) a x = 0 := by
  have h : share (fun _ => 1) a x true = share (fun _ => 1) a x false := by
    simp [share,equal_sides]
  unfold bias
  linarith [share_sum (w:=fun _ => 1) (fun _ => one_pos) a x]

end BoundaryDomains.Bounds.Local
