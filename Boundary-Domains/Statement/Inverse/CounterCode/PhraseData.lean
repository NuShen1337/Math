import Statement.Inverse.CounterCode.RequestTrace

/-! # A finite command language for rows of graph and game tables -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

def digits (i j k h : ℕ) : List Action :=
  [.clear] ++ List.replicate i .incX ++ List.replicate j .incY ++
    List.replicate k .incZ ++ List.replicate h .halve

def takeLabel (i : ℕ) := digits i 0 0 0 ++ [.take]

def samples (xs : List ℕ) := [.reset] ++ xs.reverse.flatMap takeLabel

def phrase : Request → List Action
  | .skip => []
  | .shift j => digits j 0 0 0 ++ [.shift]
  | .square j => digits j 0 0 0 ++ [.square]
  | .edge i j => digits i j 0 0 ++ [.edge]
  | .question xs => samples xs ++ [.question]
  | .certify i j k h => digits i j k h ++ [.certify]

def composeRow (rows : List Request) (posts : ℕ) := rows.flatMap phrase ++ List.replicate posts .post

end BoundaryDomains.Counter
