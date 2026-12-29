import Statement.Inverse.EffectiveCubic.NumberedGraph
import Statement.Inverse.Cubic.JoinedCubic
import Mathlib.Data.Finset.Sort

/-! # Writing the edges of a finite graph in a chosen order -/

namespace BoundaryDomains.CodeGraph

open SimpleGraph Cubic Finset

variable {V : Type} {n : ℕ}

def encodeGraph (G : SimpleGraph V) (e : V ≃ Fin n) [DecidableRel G.Adj] : Diagram where
  n := n
  edge i j := decide (G.Adj (e.symm i) (e.symm j))
  symm i j := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨Adj.symm,Adj.symm⟩
  loopless i := decide_eq_false (G.loopless.irrefl _)

def graphIso (G : SimpleGraph V) (e : V ≃ Fin n) [DecidableRel G.Adj] :
    (encodeGraph G e).G ≃g G :=
  ⟨e.symm,by
    intro i j
    exact (@decide_eq_true_iff (G.Adj (e.symm i) (e.symm j)) _).symm⟩

def numerate (V : Type) [Fintype V] [Encodable V] : V ≃ Fin (Fintype.card V) :=
  letI : LinearOrder V := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let f : Fin (Fintype.card V) ≃ ↥(univ : Finset V) := (univ.orderIsoOfFin rfl).toEquiv
  (f.trans (Equiv.subtypeUnivEquiv mem_univ)).symm

def siteNumber (n : ℕ) : Site n ≃ Fin (n+1+n) := finSumFinEquiv

end BoundaryDomains.CodeGraph
