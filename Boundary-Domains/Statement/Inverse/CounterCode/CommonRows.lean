import Statement.Inverse.CounterCode.PhraseData

/-! # The shared shift, projection and ordered-pair tests -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

def shifts (n : ℕ) := (List.range (n-1)).map (fun j => Request.shift (j+1))

def squares (n : ℕ) := (List.range n).map Request.square

def pairRows (n : ℕ) (p : ℕ → ℕ → Prop) (f : ℕ → ℕ → Request) :=
  (List.range n).flatMap fun i =>
    (List.range n).flatMap fun j => if p i j then [f i j] else []

def spell (rows : List Request) := rows.flatMap phrase

end BoundaryDomains.Counter
