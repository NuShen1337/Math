import Statement.Bounds.Petersen.Pairs

/-! # Tensor coordinates for clusters and repeated frames -/

noncomputable section
namespace BoundaryDomains.Bounds.Petersen

open Finset Matrix

def tuples (a q : ℕ) : Fin (a^q) ≃ (Fin q → Fin a) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

def tensor (q : ℕ) : Block ℝ (10^q) (10^q) :=
  Matrix.of fun i j => ∏ s, (single (tuples 10 q i s) (tuples 10 q j s) : ℝ)

def design (q : ℕ) : Matrix (Fin q → Fin 16) (Fin (10^q)) ℝ :=
  Matrix.of fun u i => ∏ s, (feature (tuples 10 q i s) (u s) : ℝ)

def twoChoices (q : ℕ) (b : Fin q → Fin 2) : Fin (10^q) :=
  (tuples 10 q).symm fun s => optionPair (b s)

def column (q : ℕ) (i : Fin (10^q)) (u : Fin (2^q)) : Fin (5^q) :=
  (tuples 5 q).symm fun s => pick (tuples 10 q i s) (tuples 2 q u s)

def repeatedColumn (q l : ℕ) (i : Fin (10^q)) (u : Fin (l*2^q)) : Fin (l*5^q) :=
  finProdFinEquiv ((finProdFinEquiv.symm u).1, column q i (finProdFinEquiv.symm u).2)

end BoundaryDomains.Bounds.Petersen
