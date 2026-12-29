import Statement.Inverse.Programs.ProgramData

/-! # The effective polynomial list for cyclic division -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V W J : Type*} {m : ℕ}

def rename (α : V → W) : Expr V → Expr W
  | .var i => .var (α i)
  | .const q => .const q
  | .add f g => .add (rename α f) (rename α g)
  | .mul f g => .mul (rename α f) (rename α g)
  | .adj f => .adj (rename α f)

def difference (f g : Expr V) : Expr V := .add f (.mul (.const (-1)) g)

def power (f : Expr V) : ℕ → Expr V
  | 0 => .const 1
  | n+1 => .mul (power f n) f

def occurrence [DecidableEq V] (i : V) : Expr V → ℕ
  | .var k => if i = k then 1 else 0
  | .const _ => 0
  | .add f g | .mul f g => occurrence i f + occurrence i g
  | .adj f => occurrence i f

/-- An upper bound for the sum of the absolute coefficients weighted by
word length, computed directly on the polynomial syntax. -/
def lengthWeight : Expr V → ℝ
  | .var _ => 1
  | .const _ => 0
  | .add f g => lengthWeight f + lengthWeight g
  | .mul f g => weight f * lengthWeight g + lengthWeight f * weight g
  | .adj f => lengthWeight f

/-- The two extra letters represent V and S in the paper. -/
def rotor : Expr (V ⊕ Bool) := .var (.inr false)

def marker : Expr (V ⊕ Bool) := difference (.const 1) (.var (.inr true))

def orbit : ℕ → Expr (V ⊕ Bool)
  | 0 => .const 0
  | n+1 => .add (orbit n) (.mul (.mul (power rotor n) marker) (.adj (power rotor n)))

def coverTest (m : ℕ) : Expr (V ⊕ Bool) := difference (.const 2) (orbit m)

def crossing (i : V) : Expr (V ⊕ Bool) :=
  difference (.mul (.var (.inl i)) rotor) (.mul rotor (.var (.inl i)))

def coverScale (m : ℕ) (f : Expr V) : ℝ :=
  weight f + m + (m.choose 2 : ℕ) * (lengthWeight f * 2)

def commonScale [Fintype J] (L : J → Expr V) (m : ℕ) : ℝ :=
  1 + ∑ j, coverScale m (L j)

variable [DecidableEq V]

abbrev CoverIndex (L : J → Expr V) (m : ℕ) :=
  J ⊕ J ⊕ (Σ j : J, Σ i : V, Fin (m.choose 2 * occurrence i (L j)))

/-- One marked test and one copy of the orbit equation per input.
Crossings are charged once per letter and pair of positions. -/
def divide (L : J → Expr V) (m : ℕ) : CoverIndex L m → Expr (V ⊕ Bool)
  | .inl j => .mul (rename Sum.inl (L j)) marker
  | .inr (.inl _) => coverTest m
  | .inr (.inr ⟨_,i,_⟩) => crossing i

end BoundaryDomains.Program
