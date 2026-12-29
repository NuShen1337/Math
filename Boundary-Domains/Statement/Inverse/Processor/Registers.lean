import Statement.Inverse.Payment.PayData
import Statement.Inverse.Counter.PacketData

/-! # The three constant registers of a verification segment -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

abbrev Core := Option Bool

def keyP : Core := none
def keyZ : Core := some false
def keyV : Core := some true

def basis (P X Y : R) : Core → R
  | none => P
  | some false => X
  | some true => Y

def defectAt (f : Core → R) : Core → R
  | none => f keyP*star (f keyP)-f keyP
  | some i => star (f (some i))*f (some i)-1

structure Valid (S : Subring R) (f : Core → R) : Prop where
  proj : IsStarProjection (f keyP)
  units : ∀ i, f (some i) ∈ unitary R
  inside : ∀ i, f i ∈ S

def Repairs (D : Scale R) (S : Subring R) : Prop :=
  ∀ X ∈ S, ∃ U ∈ S, U ∈ unitary R ∧ D.rk (X-U) ≤ D.rk (star X*X-1)

end BoundaryDomains.Controller
