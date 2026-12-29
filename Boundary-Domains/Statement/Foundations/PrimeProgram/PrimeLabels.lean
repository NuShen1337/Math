import Statement.Foundations.Groups.RootData
import Statement.Inverse.Switches.SwitchData

/-! # Prime-dependent multiplication tables with literal shared roots -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p d : ℕ}

abbrev PrimeKey (p : ℕ) := Option (Fin 3 × LocalTable p)

abbrev PrimeEntry (p d : ℕ) := Fin 3 → LocalTable p → (Sq d)ˣ

def sharedKey (i : Fin 3) (g : LocalTable p) : Fin 3 × LocalTable p :=
  let x := Multiplicative.ofAdd g.y
  if g = right p x then (i+1,left p x) else (i,g)

def primeItem (i : Fin 3) (g : LocalTable p) : Expr (PrimeKey p) :=
  if g = 1 then .const 1 else .var (some (sharedKey i g))

def primeRead {X : BoundaryDomains.Table (PrimeKey p) d} (h : Feasible .complex X) :
    PrimeEntry p d := fun i g =>
  if g = 1 then 1 else
    let v := some (sharedKey i g)
    ⟨X v,(X v)ᴴ,(h v).1.2,(h v).1.1⟩

def primeWrite (T : PrimeEntry p d) (Z : Sq d) :
    BoundaryDomains.Table (PrimeKey p) d
  | none => Z
  | some (i,g) => (T i g).val

end BoundaryDomains.RootTable
