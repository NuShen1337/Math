import Statement.Inverse.SharedReader.EventData

/-! # The two signed output graphs -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

def signed (s : Bool) (X : R) := if s then -X else X

def port [Algebra ℂ R] (P Q U : R) (s : Bool) :=
  (2:ℂ)⁻¹ • (P + Q + signed s (U + star U))

def middle (g : Board R) := mark (g .c₂) .snd

def first (g : Board R) := g .r₁ (false,false)

def second (g : Board R) := g .r₁ (true,false)

end BoundaryDomains.Free
