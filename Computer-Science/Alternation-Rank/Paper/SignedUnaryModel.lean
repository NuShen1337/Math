import Paper.EmptyRawModel

namespace NPOracle.SignedUnary

open NegativeSharp NegativeRaw SATQueryCertificate ThresholdEncoding

def matrix {n : Nat} (bits : List Bool) (i : Fin n) (j : Fin i.val) :=
  bits[j.val + n * i.val]?.getD false = true

def graph (n : Nat) (bits : List Bool) : SignedDAG n :=
  ⟨matrix bits, matrix (bits.drop (n*n))⟩

def circuit (u : List Bool) := instanceWord (instanceWord u)
def edges (u : List Bool) := cutWord (instanceWord u)
def size (u : List Bool) := D0.width (circuit u)
def level (u : List Bool) := (cutWord u).length - 1

/-- Unused matrix cells are ignored. Invalid circuit words retain D0's
constant-false semantics. Both frames and the unary threshold must be exact. -/
def WellFormed (u : List Bool) :=
  u = frame (frame (circuit u) (edges u)) (unary (level u)) ∧
    (edges u).length = size u * size u + size u * size u

def language (u : List Bool) :=
  WellFormed u ∧ RankAtLeast (graph (size u) (edges u)) (D0.eval (circuit u))
    (topSystem _) (level u)

end NPOracle.SignedUnary
