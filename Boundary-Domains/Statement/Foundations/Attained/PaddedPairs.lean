import Statement.Foundations.Attained.WordPairs

/-! # A graph on all pair labels with invalid labels made universal -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def bound (q : ℕ) := 2^q * 2^q

def allows (a : Board) (i j : ℕ) : Prop :=
  valid a i ∧ valid a j ∧ ordered a i j

def allPairs (a : Board) : Graph where
  n := bound a.1
  G :=
    { Adj i j := i ≠ j ∧ ¬allows a i j ∧ ¬allows a j i
      symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.2,h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }

def inhabitedPairs (a : Board) : Prop := ∃ i < bound a.1, valid a i

def bias (a : Board) : ℕ :=
  if response a (fun _ => false) = response a (fun _ => true) then 0 else 1

def cut (a : Board) : ℚ := ((a.2.2.2 : ℚ) - bias a) / 2

end BoundaryDomains.Attained
