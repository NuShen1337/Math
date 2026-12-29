import Statement.Foundations.Experiments.Model

/-! # Matrices whose entries lie in one of the four coefficient fields -/

namespace BoundaryDomains

def Entries {α β : Type} (F : Coeff) (A : Matrix α β ℂ) : Prop :=
  ∀ i j, F.admits (A i j)

end BoundaryDomains
