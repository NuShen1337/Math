import Statement.Inverse.FreeFrame.OrbitData
import Statement.Foundations.FiniteTest.MatrixSyntax

/-! # Finite arrays of rational coefficients and signed words -/

noncomputable section
namespace BoundaryDomains.KernelDecision

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Effective Short Orbit FiniteTest
open scoped Matrix Matrix.Norms.L2Operator
variable {I V : Type} {d k j m l : ℕ}

/-- Generator count, length bound, equation count, terms per equation, data. -/
abbrev Packet := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev vars (c : Packet) := c.1
abbrev depth (c : Packet) := c.2.1
abbrev rows (c : Packet) := c.2.2.1
abbrev width (c : Packet) := c.2.2.2.1

def lookup : ℕ → ℕ → ℕ
  | n, 0 => n.unpair.1
  | n, t+1 => lookup n.unpair.2 t

def get (c : Packet) (i a t : ℕ) :=
  lookup (lookup (lookup c.2.2.2.2 i) a) t

def coeff (c : Packet) (i a : ℕ) := (read (get c i a 0) : ℚ)

def slot (c : Packet) (i a t : ℕ) := (get c i a (t+1)).unpair

/-- Out-of-range indices pad short words by identities. -/
def prefixWord (c : Packet) (i a : ℕ) : ℕ → Wrd (Fin (vars c))
  | 0 => []
  | t+1 =>
    let g := slot c i a t
    if h : g.1 < vars c then (⟨g.1,h⟩,decide (g.2 ≠ 0)) :: prefixWord c i a t
    else prefixWord c i a t

def system (c : Packet) (i : Fin (rows c)) : Poly (Fin (vars c)) :=
  List.ofFn fun a : Fin (width c) =>
    ((coeff c i a:ℂ), prefixWord c i a (depth c))

def bound (c : Packet) : ℕ :=
  ∑ a ∈ Finset.range (depth c+1), (2*vars c)^a

abbrev Vec (d : ℕ) := EuclideanSpace ℂ (Fin d)

def residual (c : Packet) (X : Table (Fin (vars c)) d) (i : ℕ) : Square d :=
  ∑ a : Fin (width c), (coeff c i a:ℂ) • wordValue X (prefixWord c i a (depth c))

end BoundaryDomains.KernelDecision
