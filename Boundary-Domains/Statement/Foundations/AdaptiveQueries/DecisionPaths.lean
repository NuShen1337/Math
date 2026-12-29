import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Lattice.Fold

/-! # Parallel and adaptive threshold probes for an integer rank -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Finset

def largestAccepted (top : ℕ) (read : ℕ → Bool) :=
  ((range (top+1)).filter (fun k => read k = true)).sup id

def rankProbes (read : ℕ → Bool) (top : ℕ) : ℕ → ℕ → ℕ × List ℕ
  | 0, base => (base,[])
  | fuel+1, base =>
    let key := base + 2^fuel
    if key ≤ top then
      let rest := rankProbes read top fuel (if read key then key else base)
      (rest.1,key :: rest.2)
    else rankProbes read top fuel base

end BoundaryDomains.FiniteTest
