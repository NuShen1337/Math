import Theoretical.Bounds.Binary.CellMass

/-! # Summing finite differences in the reveal order -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}

theorem idx_inj : Function.Injective (@idx A _) :=
  fun _ _ h => (Fintype.equivFin A).injective (Fin.ext h)

theorem earlier {f : Word A → ℝ} (h : idx a < idx b) (hf : known (past a) f) :
    known (past b) f := by
  intro x y hxy
  exact hf x y (fun i hi => hxy i (mem_past.mpr ((mem_past.mp hi).trans h)))

theorem telescope (F : Finset A → ℝ) :
    (∑ a, (F (insert a (past a))-F (past a))) = F univ - F ∅ := by
  let J := fun n : ℕ => univ.filter fun a : A => idx a < n
  have he (a : A) : J (idx a+1) = insert a (past a) := by
    ext i
    simp only [J,mem_filter,mem_univ,true_and,mem_insert,mem_past]
    rw [← (@idx_inj A _).eq_iff (a:=i) (b:=a)]
    omega
  let f := fun i => F (J (i+1)) - F (J i)
  have ht (a : A) : F (insert a (past a))-F (past a) = f ((Fintype.equivFin A a).val) := by
    rw [← he]
    rfl
  simp only [ht]
  rw [Equiv.sum_comp (Fintype.equivFin A) (fun i => f i.val),Fin.sum_univ_eq_sum_range f]
  have hall : J (Fintype.card A) = univ := by
    ext i
    exact ⟨fun _ => mem_univ _,fun _ => mem_filter.mpr ⟨mem_univ _,(Fintype.equivFin A i).isLt⟩⟩
  have hzero : J 0 = ∅ := by simp [J]
  rw [show f = fun i => (F ∘ J) (i+1) - (F ∘ J) i from rfl,sum_range_sub]
  simp only [Function.comp_apply,hall,hzero]

theorem full_size (w : Weight A) (x : Word A) : size w univ x = w x := by
  have hh : cell univ x = {x} := by
    ext y
    rw [mem_cell,mem_singleton]
    exact ⟨fun h => funext fun i => (h i (mem_univ _)).symm,fun h i _ => by rw [h]⟩
  simp [size,hh]

theorem empty_size (w : Weight A) (x : Word A) : size w ∅ x = mass w := by
  simp [size,cell,agree,mass]

end BoundaryDomains.Bounds.Local
