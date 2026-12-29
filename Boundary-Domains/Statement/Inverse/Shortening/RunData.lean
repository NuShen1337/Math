import Statement.Inverse.EffectiveOrder.IndexOrder
import Statement.Inverse.Shortening.MeanData

/-! # Dyadic intervals and the changes of sign or letter within them -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

def changes : List (Duo V) → ℕ
  | [] => 0
  | [_] => 0
  | a::b::l => (if a = b then 0 else 1) + changes (b::l)

def blank : Duo V := (.one,.neg .one)

def sumPairs (X : Table V d) (L : List (Duo V)) := (L.map fun a => midpoint a X).sum

def compactTree : ℕ → List (Duo V) → Tree V
  | 0,L => .leaf (L.headD blank)
  | n+1,L =>
    if changes L = 0 then .leaf (L.headD blank) else
    .node (compactTree n (L.take (2^n))) (compactTree n (L.drop (2^n)))

def repeatBlocks [Fintype I] [IndexOrder I] (m : I → ℕ) (p : I → Duo V) :=
  (indices I).flatMap fun i => List.replicate (m i) (p i)

def depth [Fintype I] (m : I → ℕ) := Nat.clog 2 (∑ i, m i)

def padded [Fintype I] [IndexOrder I] (m : I → ℕ) (p : I → Duo V) :=
  repeatBlocks m p ++ List.replicate (2^depth m - ∑ i, m i) blank

def balanced [Fintype I] [IndexOrder I] (m : I → ℕ) (p : I → Duo V) :=
  compactTree (depth m) (padded m p)

end BoundaryDomains.Short
