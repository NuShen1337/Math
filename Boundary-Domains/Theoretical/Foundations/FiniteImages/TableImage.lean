import Statement.Foundations.Groups.ImageData

/-! # A finite image preserving all three multiplication tables and their shared labels -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Finset

variable {p : ℕ} {A : Type} [Ring A] [Algebra (ZMod p) A] (D : Fin 5 → A)

theorem slot_zero : slotValue D (0 : Slot p) = 0 := by
  ext i j
  simp [slotValue]

theorem centre_zero : centreValue D (0 : Centre p) = 0 := by
  ext i j
  simp [centreValue]

theorem slot_add (x y : Slot p) : slotValue D (x+y) = slotValue D x + slotValue D y := by
  ext i j
  simp [slotValue,add_smul,sum_add_distrib]

theorem centre_add (x y : Centre p) :
    centreValue D (x+y) = centreValue D x + centreValue D y := by
  ext i j
  simp [centreValue,add_smul,sum_add_distrib]

theorem centre_bracket (x y : Slot p) :
    centreValue D (bracket x y) = slotValue D x * slotValue D y := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, slotValue,centreValue,of_apply,bracket,
    add_smul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, mul_smul, Finset.smul_sum]
  congr 1 <;> rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro s _ <;>
    apply Finset.sum_congr rfl <;> intro t _ <;> exact smul_comm _ _ _

theorem slot_single (i j : Fin 2) (k : Fin 5) (r : ZMod p) :
    slotValue D (Pi.single (i,j,k) r) = single i j (r • D k) := by
  ext u v
  by_cases h : i=u ∧ j=v
  · rcases h with ⟨rfl,rfl⟩
    simp [slotValue,Pi.single_apply,ite_smul,Finset.sum_ite_eq']
  simp [slotValue,Pi.single_apply,h,Prod.mk.injEq,eq_comm (a:=u),
    eq_comm (a:=v),← and_assoc]

theorem table_one (a : Fin 3) : tableValue D a (1 : LocalTable p) = 1 := by
  change tableValue D a (tableOne p) = 1
  simp [tableValue,tableOne,slot_zero,centre_zero]

theorem table_product (a : Fin 3) (g h : LocalTable p) :
    tableValue D a (g*h) = tableValue D a g * tableValue D a h := by
  have h01 : a ≠ a+1 := by revert a; decide
  have h02 : a ≠ a+2 := by revert a; decide
  have h12 : a+1 ≠ a+2 := by revert a; decide
  change tableValue D a (tableMul g h) = _
  simp only [tableValue,tableMul,slot_add,centre_add,centre_bracket,single_add,
    add_mul,mul_add,one_mul,mul_one,single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ h01.symm,
    single_mul_single_of_ne _ _ _ _ h02.symm,
    single_mul_single_of_ne _ _ _ _ h12.symm]
  abel

theorem left_image (a : Fin 3) (x : Root p) :
    tableValue D a (left p x) = rootValue D a x := by
  change tableValue D a ⟨x.toAdd,0,0⟩ = _
  simp [tableValue,slot_zero,centre_zero,rootValue]

theorem right_image (a : Fin 3) (x : Root p) :
    tableValue D a (right p x) = rootValue D (a+1) x := by
  have he : a+1+1 = a+2 := by revert a; decide
  change tableValue D a ⟨0,x.toAdd,0⟩ = _
  simp [tableValue,slot_zero,centre_zero,rootValue,he]

theorem realize_tables :
    ∃ F : Fin 3 → LocalTable p →* (SixRows A)ˣ,
      (∀ a x, (F a (left p x)).val = rootValue D a x) ∧
      (∀ a x, F a (right p x) = F (a+1) (left p x)) := by
  let T : Fin 3 → LocalTable p →* SixRows A := fun a =>
    ⟨⟨tableValue D a,table_one D a⟩,table_product D a⟩
  refine ⟨fun a => (T a).toHomUnits,fun a x => left_image D a x,?_⟩
  intro a x
  apply Units.ext
  exact (right_image D a x).trans (left_image D (a+1) x).symm

end BoundaryDomains.RootTable
