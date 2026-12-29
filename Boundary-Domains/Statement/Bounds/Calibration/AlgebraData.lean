import Statement.Bounds.Panel.BoxData
import Statement.Inverse.Programs.ProgramData

/-! # A finite multiplication table with a signed output list -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

structure ProductList (L J : Type) where
  id : L
  laws : L → L → L → Prop
  letter : J → L
  sign : J → Bool
  pivot : J
  positive : sign pivot = false

structure Action (F : Coeff) (S : ProductList L J) (X : Table L s) : Prop where
  field : ∀ a, Entries F (X a)
  basis : ∀ a, X a ∈ unitary (Square s)
  unit : X S.id = 1
  product : ∀ a b c, S.laws a b c → X a * X b = X c

def bill [Fintype J] (S : ProductList L J) (X : Table L s) : Square s :=
  ∑ j, Reader.flip (S.sign j) (X (S.letter j))

def relation (S : ProductList L J) (a b c : L) : Prop :=
  S.laws a b c ∨ (a = S.id ∧ b = c) ∨ (b = S.id ∧ a = c)

def transport (A B : Block ℂ d s) (M : Square s) := B*M*Aᴴ

def localMap (A B : Block ℂ d s) (U : Square d) := Bᴴ*U*A

end BoundaryDomains.Bounds.Panels
