import Statement.Inverse.Printer.ActData
import Statement.Inverse.Printer.RequestData

/-! # Numerical interpretation of the integer cursors -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

def lens (V : R) := scalar (1/4) * (scalar 2 + V + star V)

def look (g : Core → R) (j : ℕ) :=
  Payment.probe (g keyP) (g keyZ) (lens (g keyV)) j

def portion (g : Core → R) (j : ℕ) :=
  g keyZ ^ j * look g j * star (g keyZ ^ j)

def pool (g : Core → R) (k : ℕ) := ∑ j ∈ range k, portion g j

def sumOf (g : Core → R) (l : List ℕ) := (l.map (look g)).sum

def massAt (l : List ℕ) : R := scalar (dyad l.length)

def recordAt (g : Core → R) (c : Cursor) : Aux → R
  | .x => g keyZ ^ c.x
  | .y => g keyZ ^ c.y
  | .z => g keyZ ^ c.z
  | .rate => scalar (dyad c.halves)
  | .mass => massAt c.sample
  | .avg => massAt c.sample * sumOf g c.sample
  | .power => g keyZ ^ c.count
  | .total => pool g c.count

def loadAt (g : Core → R) (c : Cursor) : Cell Aux → R
  | .inl i => g i
  | .inr i => recordAt g c i

def inspect (g : Core → R) : Request → R
  | .skip => 0
  | .shift j => g keyP*(g keyZ)^j*g keyP
  | .square j => look g j-look g j*look g j
  | .edge i j => look g i*look g j
  | .question l => massAt l * (g keyP-sumOf g l)
  | .certify i j k h =>
    let C := Payment.probe (g keyP) (g keyZ) (g keyV) k
    let B := look g i*look g j
    star C*C + star B*B - scalar (dyad h)*g keyP

end BoundaryDomains.Controller
