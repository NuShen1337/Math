import Statement.Foundations.Groups.ImageData

/-! # Counting the cosets of the center in the generated finite image -/

noncomputable section
namespace BoundaryDomains.RootTable

open Forms

/-- The dimension is the number of cosets of the cyclic subgroup generated
by the word in a finite image of the three tables. -/
def RegularOrder (j d : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G) (F : Fin 3 → LocalTable Order →* G) (w : G),
    (∀ i x, F i (right Order x) = F (i+1) (left Order x)) ∧
    readWord (fun i x => F i (left Order x)) (mainWord Order) = w ∧
    w ∈ Subgroup.center G ∧ orderOf w = Order^j-1 ∧
    Subgroup.closure {x : G | ∃ i y, F i y = x} = ⊤ ∧
    d * (Order^j-1) = Nat.card G ∧
    Nat.card G ≤ (Order^j)^(36*(Order^j-1)^2)

end BoundaryDomains.RootTable
