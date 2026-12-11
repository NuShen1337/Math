import Theoretical.Quantum.HilbertBoundModel

namespace NPOracle

namespace HilbertBound

/-- Leaves are consecutive intervals. An internal split joins two consecutive
intervals without inserting any ranks. -/
inductive CutTree where
  | leaf (length : Nat)
  | fork (left right : CutTree)

namespace CutTree

def length : CutTree → Nat
  | .leaf n => n
  | .fork l r => l.length + r.length

def depth : CutTree → Nat
  | .leaf _ => 0
  | .fork l r => max l.depth r.depth + 1

def zeroInLeaves (K : Nat → Nat → ℝ) (lo : Nat) : CutTree → Prop
  | .leaf n => ∀ i < n, ∀ j < n, K (lo + i) (lo + j) = 0
  | .fork l r => l.zeroInLeaves K lo ∧ r.zeroInLeaves K (lo + l.length)

end CutTree

end HilbertBound

end NPOracle
