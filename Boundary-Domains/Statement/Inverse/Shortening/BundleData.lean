import Statement.Inverse.EffectiveOrder.IndexOrder
import Statement.Inverse.Shortening.MeanData

/-! # Disjoint auxiliary sets for a finite family -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

abbrev Bundle (P : I → Network V) := Σ i : I, (P i).Aux

def privateWire (P : I → Network V) (i : I) : V ⊕ (P i).Aux → V ⊕ Bundle P :=
  splice (fun a => (⟨i,a⟩ : Bundle P))

def restrict (P : I → Network V) (Y : Table (Bundle P) d) (i : I) : Table (P i).Aux d :=
  fun y => Y ⟨i,y⟩

def together {P : I → Network V} (Y : ∀ i : I, Table (P i).Aux d) : Table (Bundle P) d :=
  fun a => Y a.1 a.2

def privateAtom (P : I → Network V) (i : I) := (P i).result.1.rename (privateWire P i)

def relabel (P : I → Network V) (i : I) :=
  (P i).rows.map (Gate.rename (privateWire P i))

def aggregate [Fintype I] [IndexOrder I] (P : I → Network V) :=
  (indices I).flatMap (relabel P)

def gateList (R : List (Gate V)) (i : Fin R.length) := R[i].term

end BoundaryDomains.Short
