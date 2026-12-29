import Statement.Foundations.Groups.RootData

/-! # The six rows of the finite image in two-by-two blocks -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Finset

variable {p : ℕ} {A : Type} [Ring A] [Algebra (ZMod p) A]

abbrev PairBlock (A : Type) := Matrix (Fin 2) (Fin 2) A

abbrev SixRows (A : Type) := Matrix (Fin 3) (Fin 3) (PairBlock A)

def slotValue (D : Fin 5 → A) (x : Slot p) : PairBlock A :=
  Matrix.of fun i j => ∑ r, x (i,j,r) • D r

def centreValue (D : Fin 5 → A) (x : Centre p) : PairBlock A :=
  Matrix.of fun i j => ∑ r, ∑ s, x (i,j,r,s) • (D r * D s)

def tableValue (D : Fin 5 → A) (a : Fin 3) (g : LocalTable p) : SixRows A :=
  1 + single a (a+1) (slotValue D g.x) + single (a+1) (a+2) (slotValue D g.y) +
    single a (a+2) (centreValue D g.z)

def rootValue (D : Fin 5 → A) (a : Fin 3) (g : Root p) : SixRows A :=
  1 + single a (a+1) (slotValue D g.toAdd)

def placed (a : Fin 3) (M : PairBlock A) : SixRows A :=
  diagonal (fun i => if i = a then M else 1)

def twoSigns (x y : A) : PairBlock A :=
  diagonal (fun i => if i = 0 then x else y)

variable {G : Type} [Group G]

def readWord (F : Fin 3 → Root p → G) (w : List (Symbol p)) : G :=
  (w.map (evaluate F)).prod

def turn (x y : A) : PairBlock A :=
  (1 + single 0 1 x) * (1 + single 1 0 (-y)) * (1 + single 0 1 x)

def repeatedSigns (x y : A) : SixRows A := diagonal (fun _ => twoSigns x y)

end BoundaryDomains.RootTable
