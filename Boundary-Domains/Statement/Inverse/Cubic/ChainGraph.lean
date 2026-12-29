import Statement.Inverse.Cubic.ReachBall

/-! # The path and its closure with one unused port -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

abbrev Site (n : ℕ) := Fin (n+1) ⊕ Fin n

def evenSite (i : Fin (n+1)) : Site n := Sum.inl i
def oddSite (i : Fin n) : Site n := Sum.inr i

def port (n : ℕ) : Site n := evenSite 0
def left (i : Fin n) : Site n := evenSite i.succ
def right (i : Fin n) : Site n := oddSite i

def mark : Site n → ℕ
  | .inl i => 2*i.val
  | .inr j => 2*j.val+1

def chain (n : ℕ) : SimpleGraph (Site n) where
  Adj x y := mark x + 1 = mark y ∨ mark y + 1 = mark x
  symm.symm _ _ h := Or.symm h
  loopless := ⟨fun _ h => by omega⟩

def ringGraph (n : ℕ) : SimpleGraph (Site n) :=
  chain n ⊔ edge (port n) (evenSite (Fin.last n))

abbrev Pairs (n : ℕ) := Finset (Fin n × Fin n)

def withPairs (M : Pairs n) : SimpleGraph (Site n) :=
  ringGraph n ⊔ fromRel (fun x y => ∃ e ∈ M, x = left e.1 ∧ y = right e.2)

structure Matching (r : ℕ) (M : Pairs n) : Prop where
  first : Set.InjOn Prod.fst (↑M : Set (Fin n × Fin n))
  second : Set.InjOn Prod.snd (↑M : Set (Fin n × Fin n))
  fresh : ∀ e ∈ M, ¬(ringGraph n).Adj (left e.1) (right e.2)
  girth : (r:ℕ∞) ≤ (withPairs M).egirth

end BoundaryDomains.Cubic
