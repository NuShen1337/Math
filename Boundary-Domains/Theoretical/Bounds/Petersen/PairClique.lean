import Theoretical.Bounds.Petersen.PairPowers
import Theoretical.Bounds.Petersen.SingleClique

/-! # The largest clique in the support of the tensor power -/

noncomputable section
namespace BoundaryDomains.Bounds.Petersen

open Matrix Finset
open scoped Matrix Classical

variable {q l : ℕ} {i j : Fin (10^q)}

theorem coordinate_size (A : Finset (Fin (10^q)))
    (h : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 0 < tensor q i j) (s : Fin q) :
    (A.image fun i => tuples 10 q i s).card ≤ 2 := by
  apply pair_bound
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  by_cases g : i = j
  · rw [g,diagonal]
    norm_num
  · exact (tensor_support.mp (h i hi j hj g)) s

theorem clique_bound (A : Finset (Fin (10^q)))
    (h : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 0 < tensor q i j) : A.card ≤ 2^q := by
  let C (s : Fin q) := A.image fun i => tuples 10 q i s
  let f : ↥A → ∀ s, ↥(C s) := fun i s => ⟨tuples 10 q i.val s,mem_image_of_mem _ i.property⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact Subtype.ext ((tuples 10 q).injective (funext fun s => congrArg Subtype.val (congrFun hij s)))
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_pi] at hc
  refine hc.trans ?_
  convert prod_le_prod (s := univ) (f := fun s => Fintype.card ↥(C s)) (g := fun _ => 2)
    (fun s _ => by rw [Fintype.card_coe]; exact coordinate_size A h s) using 1
  simp

theorem choice_injective (q : ℕ) : Function.Injective (twoChoices q) := by
  intro i j hij
  exact funext fun s => option_injective (congrFun ((tuples 10 q).symm.injective hij) s)

theorem clique_max (q : ℕ) :
    IsGreatest {n | ∃ A : Finset (Fin (10^q)), A.card = n ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 0 < tensor q i j} (2^q) := by
  constructor
  · refine ⟨univ.image (twoChoices q),?_,?_⟩
    · rw [card_image_of_injective _ (choice_injective q),card_univ]
      simp
    · intro i hi j hj _
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      obtain ⟨b,_,rfl⟩ := mem_image.mp hj
      apply tensor_support.mpr
      intro s
      simpa only [twoChoices,Equiv.apply_symm_apply] using two_options (a s) (b s)
  · rintro n ⟨A,rfl,h⟩
    exact clique_bound A h

end BoundaryDomains.Bounds.Petersen
