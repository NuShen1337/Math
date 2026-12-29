import Statement.Inverse.Shortening.ShortData
import Mathlib.Logic.Encodable.Basic

/-! # Computing a binary average using equality of names -/

namespace BoundaryDomains.Short

variable {V : Type}
deriving instance DecidableEq for Atom

def runChanges [DecidableEq V] : List (Duo V) → ℕ
  | [] => 0
  | [_] => 0
  | a::b::l => (if a = b then 0 else 1) + runChanges (b::l)

def runTree [DecidableEq V] : ℕ → List (Duo V) → Tree V
  | 0,L => .leaf (L.headD blank)
  | n+1,L =>
    if runChanges L = 0 then .leaf (L.headD blank) else
    .node (runTree n (L.take (2^n))) (runTree n (L.drop (2^n)))

end BoundaryDomains.Short
