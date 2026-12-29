import Statement.Foundations.Attained.SignCode

/-! # Coded pairs and compatibility on the original dependence data -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def preserves (g q x y j : ℕ) : Prop :=
  ∀ i < q, arc g i j → x.testBit (q-1-i) → y.testBit (q-1-i)

def passes (a : Board) (x y : ℕ) : Prop :=
  ∀ j < a.1, x.testBit (a.1-1-j) →
    preserves a.2.1.1 a.1 x y j ∧ preserves a.2.1.2 a.1 y x j →
      y.testBit (a.1-1-j)

def headNum (q i : ℕ) := (i / 2^q) % 2^q

def tailNum (q i : ℕ) := i % 2^q

def records (q i : ℕ) : Word (Fin q) × Word (Fin q) :=
  (digits q (headNum q i), digits q (tailNum q i))

def valid (a : Board) (i : ℕ) : Prop :=
  Legal (signed a) (response a) (records a.1 i)

def ordered (a : Board) (i j : ℕ) : Prop :=
  tailNum a.1 i < headNum a.1 j ∧
    passes a (headNum a.1 i) (headNum a.1 j) ∧
    passes a (headNum a.1 i) (tailNum a.1 j) ∧
    passes a (tailNum a.1 i) (headNum a.1 j) ∧
    passes a (tailNum a.1 i) (tailNum a.1 j)

end BoundaryDomains.Attained
