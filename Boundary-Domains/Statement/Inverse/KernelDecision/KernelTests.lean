import Statement.Inverse.KernelDecision.Packets

/-! # Real equations for a nonzero matrix and every intermediate word value -/

noncomputable section
namespace BoundaryDomains.KernelDecision

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Effective Short Orbit FiniteTest
open scoped Matrix Matrix.Norms.L2Operator
variable {I V : Type} {d k j m l : ℕ}

def witness := coords 2 0 0
def scalar := Term.coord (0,0,0,0,0,0)
def wire (i a t : ℕ) := coords 3 (Nat.pair i a) t

def gate (c : Packet) (i a t : ℕ) : ArrayExpr :=
  let g := slot c i a t
  if g.1 < vars c then
    if g.2 = 0 then input g.1 else adj (input g.1)
  else target 1

def rowExpr (c : Packet) (i : ℕ) : ArrayExpr := fun r s =>
  csum (width c) fun a =>
    prod (.const (coeff c i a),.const 0) (wire i a (depth c) r s)

def nonzero (d : ℕ) : Term := (scalar.times (entries d witness (target 0))).gap (.const 1)

def unitaries (c : Packet) (d : ℕ) :=
  Term.total (vars c) fun u => entries d (times d (adj (input u)) (input u)) (target 1)

def pathEq (c : Packet) (d i a : ℕ) :=
  (entries d (wire i a 0) witness).plus
    (.total (depth c) fun t => entries d (wire i a (t+1)) (times d (gate c i a t) (wire i a t)))

def rowEq (c : Packet) (d i : ℕ) :=
  (Term.total (width c) fun a => pathEq c d i a).plus (entries d (rowExpr c i) (target 0))

def test (c : Packet) (d : ℕ) : Term :=
  (nonzero d).plus ((unitaries c d).plus (.total (rows c) fun i => rowEq c d i))

def unpack (x : Assignment) (d : ℕ) (c : Packet) : Table (Fin (vars c)) d :=
  fun u => mat x d (input u)

def write (c : Packet) (X : Table (Fin (vars c)) d) (W : Square d) (b : ℝ) : Assignment :=
  fun (k,a,t,r,s,f) =>
    if k = 0 then b else
    if h : r < d ∧ s < d then
      let A := if k = 1 then (if ha : a < vars c then X ⟨a,ha⟩ else 0) else
        if k = 2 then W else wordValue X (prefixWord c a.unpair.1 a.unpair.2 t) * W
      let z := A ⟨r,h.1⟩ ⟨s,h.2⟩
      if f = 0 then z.re else z.im
    else 0

end BoundaryDomains.KernelDecision
