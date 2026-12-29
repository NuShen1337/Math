import Statement.Foundations.Experiments.Model

/-! # Words in projection variables and their adjoints -/

noncomputable section
namespace BoundaryDomains.Bounds.Words

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {V I J : Type} {d : ℕ} {P T : Table V d} {h z : ℝ}

def letter (P : Table V d) (x : V × Bool) : Square d :=
  if x.2 then (P x.1)ᴴ else P x.1

def word (P : Table V d) (w : List (V × Bool)) : Square d :=
  (w.map (letter P)).prod

def evaluate [Fintype I] (P : Table V d) (a : I → ℂ)
    (w : I → List (V × Bool)) : Square d :=
  ∑ i, a i • word P (w i)

def weight [Fintype I] (a : I → ℂ) (w : I → List (V × Bool)) : ℝ :=
  ∑ i, ‖a i‖ * (w i).length

end BoundaryDomains.Bounds.Words
