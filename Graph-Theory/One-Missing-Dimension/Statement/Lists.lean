import Statement.Fifteen
import Mathlib.Combinatorics.SimpleGraph.Sum

/-! The two specified lists. Position numbers start at zero and are evaluated from right to left within a word. -/

noncomputable section
namespace Fifteen

open scoped Matrix

abbrev Seven := Fin 5 ⊕ Bool

def ui (i : Fin 5) : Seven := .inl i
def v : Seven := .inr false
def w : Seven := .inr true

def fwd {X : Type} (x : X) : Option (X × Bool) := some (x,false)
def rev {X : Type} (x : X) : Option (X × Bool) := some (x,true)

/-- `I - Uᵢ`. -/
def siteList (i : Fin 5) : Formula Seven where
  n := 2
  cap := by decide
  prev := fun _ => none
  before := by decide
  act := ![none,fwd (ui i)]
  terms := {0,1}
  first := 0
  mem := by decide
  neg := ![false,true]
  weight := 1
  pos := by decide

/-- `VV + V*V* + I + I - W - W*`. The two empty words have different targets. -/
def squareList : Formula Seven where
  n := 8
  cap := by decide
  prev := ![none,some 0,none,some 2,none,none,none,none]
  before := by decide
  act := ![fwd v,fwd v,rev v,rev v,none,none,fwd w,rev w]
  terms := {1,3,4,5,6,7}
  first := 1
  mem := by decide
  neg := ![false,false,false,false,false,false,true,true]
  weight := 5
  pos := by decide

/-- `V + V* - Σᵢ(Uᵢ + Uᵢ*)`. -/
def sumList : Formula Seven where
  n := 12
  cap := by decide
  prev := fun _ => none
  before := by decide
  act := ![fwd v,rev v,fwd (ui 0),rev (ui 0),fwd (ui 1),rev (ui 1),fwd (ui 2),rev (ui 2),
    fwd (ui 3),rev (ui 3),fwd (ui 4),rev (ui 4)]
  terms := Finset.univ
  first := 0
  mem := by decide
  neg := fun k => decide (2 ≤ k.val)
  weight := 5
  pos := by decide

def seven : Seven → Formula Seven
  | .inl i => siteList i
  | .inr false => squareList
  | .inr true => sumList

/-- The three letters of the twist list are `T,U,V` in this order. -/
def scalarList : Formula (Fin 3) where
  n := 5
  cap := by decide
  prev := fun _ => none
  before := by decide
  act := ![fwd 0,rev 0,fwd 0,rev 0,none]
  terms := Finset.univ
  first := 0
  mem := by decide
  neg := ![false,false,false,false,true]
  weight := 1
  pos := by decide

def commuteList (i : Fin 3) : Formula (Fin 3) where
  n := 4
  cap := by decide
  prev := ![none,some 0,none,some 2]
  before := by decide
  act := ![fwd 0,fwd i,fwd i,fwd 0]
  terms := {1,3}
  first := 1
  mem := by decide
  neg := ![false,false,false,true]
  weight := 1
  pos := by decide

/-- The two paths record `UV` and `TVU`. -/
def defectList : Formula (Fin 3) where
  n := 5
  cap := by decide
  prev := ![none,some 0,none,some 2,some 3]
  before := by decide
  act := ![fwd 2,fwd 1,fwd 1,fwd 2,fwd 0]
  terms := {1,4}
  first := 1
  mem := by decide
  neg := ![false,false,false,false,true]
  weight := 1
  pos := by decide

def twist : Fin 4 → Formula (Fin 3) := ![scalarList,commuteList 1,commuteList 2,defectList]

def B : ℕ := 10^12
def G := graph seven B
def C := graph twist B

/-- Disjoint copies of `K₁₅`. The first coordinate chooses the copy. -/
def padding (q : ℕ) : SimpleGraph (Fin q × Axis) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

def H₀ := PackingToRank.transfer (G ⊕g padding (Q twist B))
def H₁ := PackingToRank.transfer (G ⊕g C)

end Fifteen
end
