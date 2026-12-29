import Statement.Foundations.Experiments.Resources

/-! # Mesh, denominator budget and threshold witnesses at fixed order -/

noncomputable section
namespace BoundaryDomains.GridCost

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r m n b N : ℕ} {A B : Block ℂ d r} {P Q : Square d}
variable {V : Type*} {E : V → V → Prop} {η z τ : ℝ}

def grid (d : ℕ) (η : ℝ) : ℕ := ⌈8*(d:ℝ)/η⌉₊

def budget (n d : ℕ) (η : ℝ) : ℕ := (2*grid d η)^(2*n*d)

def integral (W : Block ℤ d r) : Block ℂ d r := W.map (Int.castRingHom ℂ)

def rounded (N : ℕ) (A : Block ℂ d r) : Block ℤ d r :=
  Matrix.of fun i j => round ((N:ℝ)*(A i j).re)

def fixedScores [Fintype V] (E : V → V → Prop) (d B : ℕ) (z : ℝ) : Set ℝ :=
  {s | ∃ P : Table V d, Fits .rational E z P ∧ (∃ b ≤ B, Clears b P) ∧ score P = s}

def fixedOptimum [Fintype V] (E : V → V → Prop) (d B : ℕ) (z : ℝ) :=
  sSup (fixedScores E d B z)

def denominators [Fintype V] (E : V → V → Prop) (d : ℕ) (z τ : ℝ) : Set ℕ :=
  {b | ∃ P : Table V d, Fits .rational E z P ∧ Clears b P ∧ τ ≤ score P}

def minimum [Fintype V] (E : V → V → Prop) (d : ℕ) (z τ : ℝ) :=
  sInf (denominators E d z τ)

def bits (b : ℕ) : ℕ := Nat.log 2 b + 1

end BoundaryDomains.GridCost
