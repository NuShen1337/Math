import Statement.Foundations.PrimeProgram.PrimeLabels
import Statement.Foundations.Groups.ImageData

/-! # The same signed word and the same polynomial at every prime -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p d : ℕ}

def primeLetter (a : Symbol p) : Expr (PrimeKey p) :=
  let e := primeItem a.1.1 (left p a.1.2)
  if a.2 then .adj e else e

def primeProduct : List (Symbol p) → Expr (PrimeKey p)
  | [] => .const 1
  | a :: w => .mul (primeLetter a) (primeProduct w)

def primePhase (T : PrimeEntry p d) : Sq d :=
  (readWord (fun i x => T i (left p x)) (mainWord p)).val

def primeTarget (p : ℕ) : Expr (PrimeKey p) := .var none

end BoundaryDomains.RootTable
