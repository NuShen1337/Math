import Statement.Foundations.MagicSquare.MagicData

/-! # The product of the row signs cannot equal the product of the column signs -/

noncomputable section
namespace BoundaryDomains.Magic

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

theorem spin_product (c : Context) (a : Answer) :
    ∏ k, spin (signs c a k) = spin (oddLine c) := by
  rw [Fin.prod_univ_three]
  change spin a.1 * spin a.2 * spin ((a.1 ^^ a.2) ^^ oddLine c) = _
  rcases a with ⟨x,y⟩
  cases x <;> cases y <;> cases oddLine c <;> decide

theorem signs_exact (c : Context) (f : Fin 3 → Bool) :
    (∏ k, spin (f k)) = spin (oddLine c) ↔ ∃! a, signs c a = f := by
  constructor
  · intro h
    refine ⟨(f 0,f 1),?_,fun a ha => Prod.ext (congrFun ha 0) (congrFun ha 1)⟩
    rw [Fin.prod_univ_three] at h
    have key : ∀ a b t r : Bool, spin a * spin b * spin t = spin r →
        ((a ^^ b) ^^ r) = t := by decide
    funext k
    fin_cases k
    · rfl
    · rfl
    · exact key _ _ _ _ h
  · rintro ⟨a,rfl,_⟩
    exact spin_product c a

theorem no_consistent_six (a : Context → Answer) :
    ¬∀ i j, signs (.inl i) (a (.inl i)) j = signs (.inr j) (a (.inr j)) i := by
  intro h
  have he : (∏ i : Fin 3, spin (oddLine (.inl i))) =
      ∏ j : Fin 3, spin (oddLine (.inr j)) := by
    calc
      _ = ∏ i : Fin 3, ∏ j, spin (signs (.inl i) (a (.inl i)) j) :=
        prod_congr rfl fun i _ => (spin_product _ _).symm
      _ = ∏ j : Fin 3, ∏ i, spin (signs (.inr j) (a (.inr j)) i) := by
        rw [Finset.prod_comm]
        exact prod_congr rfl fun j _ => prod_congr rfl fun i _ => congrArg spin (h i j)
      _ = _ := prod_congr rfl fun j _ => spin_product _ _
  rw [Fin.prod_univ_three,Fin.prod_univ_three] at he
  exact (by decide : ¬ (spin (oddLine (.inl 0)) * spin (oddLine (.inl 1)) *
      spin (oddLine (.inl 2)) = spin (oddLine (.inr 0)) * spin (oddLine (.inr 1)) *
      spin (oddLine (.inr 2)))) he

end BoundaryDomains.Magic
