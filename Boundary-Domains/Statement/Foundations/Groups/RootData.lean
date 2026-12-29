import Statement.Foundations.Groups.GroupData
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-! # The two root spaces and their tensor-valued pairing in explicit coordinates -/

noncomputable section
namespace BoundaryDomains.RootTable

open Finset
open Forms LocalRepair RankCost

variable {p : ℕ}

abbrev Entry := Fin 2 × Fin 2 × Fin 5

abbrev TensorEntry := Fin 2 × Fin 2 × Fin 5 × Fin 5

abbrev Slot (p : ℕ) := Entry → ZMod p

abbrev Centre (p : ℕ) := TensorEntry → ZMod p

abbrev Root (p : ℕ) := Multiplicative (Slot p)

def bracket (x y : Slot p) : Centre p :=
  fun ⟨a,b,r,s⟩ => x (a,0,r) * y (0,b,s) + x (a,1,r) * y (1,b,s)

structure LocalTable (p : ℕ) where
  x : Slot p
  y : Slot p
  z : Centre p

def coordinates (p : ℕ) : LocalTable p ≃ Slot p × Slot p × Centre p where
  toFun a := (a.x,a.y,a.z)
  invFun a := ⟨a.1,a.2.1,a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance tableFinite [NeZero p] : Fintype (LocalTable p) :=
  Fintype.ofEquiv _ (coordinates p).symm

def tableMul (a b : LocalTable p) : LocalTable p :=
  ⟨a.x+b.x,a.y+b.y,a.z+b.z+bracket a.x b.y⟩

def tableInv (a : LocalTable p) : LocalTable p := ⟨-a.x,-a.y,-a.z+bracket a.x a.y⟩

def tableOne (p : ℕ) : LocalTable p := ⟨0,0,0⟩

instance tableGroup : Group (LocalTable p) where
  one := tableOne p
  mul := tableMul
  inv := tableInv
  mul_assoc a b c := by
    change tableMul (tableMul a b) c = tableMul a (tableMul b c)
    simp only [tableMul,add_assoc]
    congr 1
    funext t
    rcases t with ⟨u,v,r,s⟩
    simp only [bracket,Pi.add_apply]
    ring
  one_mul a := by
    change tableMul (tableOne p) a = a
    simp only [tableMul,tableOne,zero_add]
    congr 1
    funext t
    rcases t with ⟨u,v,r,s⟩
    simp [bracket]
  mul_one a := by
    change tableMul a (tableOne p) = a
    simp only [tableMul,tableOne,add_zero]
    congr 1
    funext t
    rcases t with ⟨u,v,r,s⟩
    simp [bracket]
  inv_mul_cancel a := by
    change tableMul (tableInv a) a = tableOne p
    simp only [tableMul,tableInv,tableOne,neg_add_cancel]
    congr 1
    funext t
    rcases t with ⟨u,v,r,s⟩
    simp only [bracket,Pi.neg_apply,Pi.add_apply,Pi.zero_apply]
    ring

def left (p : ℕ) : Root p →* LocalTable p where
  toFun x := ⟨x.toAdd,0,0⟩
  map_one' := rfl
  map_mul' x y := by
    change LocalTable.mk (x.toAdd+y.toAdd) 0 0 =
      LocalTable.mk (x.toAdd+y.toAdd) (0+0) (0+0+bracket x.toAdd 0)
    simp only [add_zero,zero_add]
    congr 1
    funext t
    rcases t with ⟨u,v,r,s⟩
    simp [bracket]

def right (p : ℕ) : Root p →* LocalTable p where
  toFun y := ⟨0,y.toAdd,0⟩
  map_one' := rfl
  map_mul' x y := by
    change LocalTable.mk 0 (x.toAdd+y.toAdd) 0 =
      LocalTable.mk (0+0) (x.toAdd+y.toAdd) (0+0+bracket 0 y.toAdd)
    simp only [add_zero,zero_add]
    congr 1
    funext t
    rcases t with ⟨u,v,r,s⟩
    simp [bracket]

def central (z : Centre p) : LocalTable p := ⟨0,0,z⟩

def switchMap (p : ℕ) (y : Root p) : Root p →* LocalTable p where
  toFun x := central (-bracket x.toAdd y.toAdd)
  map_one' := by
    change LocalTable.mk 0 0 (-bracket (0 : Slot p) y.toAdd) = LocalTable.mk 0 0 0
    congr 1
    funext t
    rcases t with ⟨u,v,r,s⟩
    simp [bracket]
  map_mul' a b := by
    change LocalTable.mk 0 0 (-bracket (a.toAdd+b.toAdd) y.toAdd) =
      LocalTable.mk (0+0) (0+0)
        (-bracket a.toAdd y.toAdd + -bracket b.toAdd y.toAdd + bracket 0 0)
    simp only [add_zero]
    congr 1
    funext t
    rcases t with ⟨u,v,r,s⟩
    simp only [Pi.add_apply,Pi.neg_apply,Pi.zero_apply,bracket]
    ring

abbrev Marks := Bool × Entry

def letter (p : ℕ) (a : Marks) : LocalTable p :=
  let z : Root p := Multiplicative.ofAdd (Pi.single a.2 1)
  if a.1 then left p z else right p z

def written {G S : Type} [Group G] (b : S → G) (g : G) : Prop :=
  ∃ w : List S, (w.map b).prod = g

abbrev Symbol (p : ℕ) := (Fin 3 × Root p) × Bool

def revWord (w : List (Symbol p)) := w.reverse.map (fun s => (s.1,!s.2))

def commWord (u v : List (Symbol p)) := u ++ v ++ revWord u ++ revWord v

def singletonWord (a : Fin 3) (u v : Fin 2) (q : Fin 5) (r : ZMod p) :
    List (Symbol p) := [((a,Multiplicative.ofAdd (Pi.single (u,v,q) r)),false)]

def internalWord (a : Fin 3) (u v : Fin 2) (q : Fin 5) (r : ZMod p) : List (Symbol p) :=
  commWord (commWord (singletonWord a u 0 q r) (singletonWord (a+1) 0 0 0 1))
    (singletonWord (a+2) 0 v 0 1)

def swapWord (a : Fin 3) (q t : Fin 5) (r s : ZMod p) : List (Symbol p) :=
  internalWord a 0 1 q r ++ internalWord a 1 0 t (-s) ++ internalWord a 0 1 q r

def pairWord (p : ℕ) (a : Fin 3) (q t : Fin 5) : List (Symbol p) :=
  swapWord a q t 1 1 ++ swapWord a 0 0 (-1) (-1)

def diagonalWord (p : ℕ) (q t : Fin 5) : List (Symbol p) :=
  pairWord p 0 q t ++ pairWord p 1 q t ++ pairWord p 2 q t

def mainWord (p : ℕ) : List (Symbol p) :=
  commWord (diagonalWord p 1 2) (diagonalWord p 3 4)

variable {H : Type} [Group H]

def evaluate (F : Fin 3 → Root p → H) (v : Symbol p) : H :=
  let M := F v.1.1 v.1.2
  if v.2 then M⁻¹ else M

def readRoots (T U V : LocalTable p → H) (a : Fin 3) (x : Root p) : H :=
  if a = 0 then U (left p x) else if a = 1 then T (left p x) else V (left p x)

abbrev Order := Forms.characteristic

instance orderNonzero : NeZero Order := ⟨by decide⟩

variable {d : ℕ}

abbrev Table (d : ℕ) := LocalTable Order → (Sq d)ˣ

def Links (T U V : Table d) : Prop :=
  joinsAt (left Order) (right Order) T U ∧ joinsAt (left Order) (right Order) U V ∧
    joinsAt (left Order) (right Order) V T

def phase (T U V : Table d) : Sq d :=
  ((mainWord Order).map fun a => (evaluate (readRoots T U V) a).val).prod

def errorSum (T U V : Table d) := mass T + mass U + mass V

def unitLoss (T U V : Table d) (Z : Sq d) : ℕ :=
  2*wordConstant 720*errorSum T U V + 2*(Z-phase T U V).rank + (quartic Z).rank

def firstLoss (T U V : Table d) (Z : Sq d) : ℕ :=
  errorSum T U V + (Z-phase T U V).rank + (quartic Z).rank

end BoundaryDomains.RootTable
