import Statement.Inverse.Neutral.NeutralData
import Statement.Inverse.LayerPrice.BoxData

/-! # Nested direct sums for a finite run -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

abbrev size (d n : ℕ) := Nat.rec (motive:=fun _ => ℕ) d (fun _ m => m+m) n

def copies (X : Square d) : (n : ℕ) → Square (size d n)
  | 0 => X
  | n+1 => diagonalPair (copies X n,copies X n)

def levels (f : ℕ → Square d) : (n : ℕ) → Square (size d n)
  | 0 => 0
  | n+1 => diagonalPair (copies (f 0) n,levels (fun t => f (t+1)) n)

def attach (W : Split (Square d)) (p : ℚ) : Split (Square (d+d)) where
  H := diagonalPair (1,(p:ℂ) • W.H)
  head := fun i => if i then quad 0 1 0 0 else quad 1 0 0 0
  tail := fun i => quad 0 0 (W.head i) (W.tail i)

def stack (p : ℚ) (d : ℕ) : (n : ℕ) → Split (Square (size d n))
  | 0 => ⟨0,fun i => if i then 0 else 1,fun i => if i then 1 else 0⟩
  | n+1 => attach (stack p d n) p

def mixed (f g : Bool → Square d) (X : Square d) :=
  star (f false)*X*g false+star (f true)*X*g true

structure FrameRules (F : Coeff) (W : Split (Square d)) : Prop where
  upper : ∀ i, Entries F (W.head i)
  lower : ∀ i, Entries F (W.tail i)
  left : pull W.head 1=1
  right : pull W.tail 1=1
  first : mixed W.head W.tail 1=0
  second : mixed W.tail W.head 1=0
  rows : ∀ i j, W.head i*star (W.head j) + W.tail i*star (W.tail j) = slot (Square d) i j

end BoundaryDomains.Controller
