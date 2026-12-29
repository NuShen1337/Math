import Statement.Bounds.Panel.PanelData

/-! # Arbitrary finite orthogonal frames and unnormalized columns -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

structure Box [Fintype I] (F : Coeff) (Z : I → Block ℂ d s) : Prop where
  field : ∀ i, Entries F (Z i)
  gram : ∀ i j, (Z i)ᴴ * Z j = if i = j then 1 else 0
  order : d = Fintype.card I * s

def pack [Fintype I] (Z : I → Block ℂ d s) (f : I → Square s) : Block ℂ d s :=
  ∑ i, Z i * f i

def flat (n : ℕ) (A : Block ℂ d s) : Square d :=
  (n : ℂ)⁻¹ • (A * Aᴴ)

def tag (e : I × Fin s ≃ Fin d) (i : I) : Block ℂ d s :=
  Matrix.of fun x y => if x = e (i,y) then 1 else 0

end BoundaryDomains.Bounds.Panels
