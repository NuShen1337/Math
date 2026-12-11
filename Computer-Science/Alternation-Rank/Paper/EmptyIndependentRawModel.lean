import Paper.EmptyIndependentClockModel

namespace NPOracle.EmptyIndependent.Raw

/-- A missing delimiter gives an empty suffix. Re-encoding detects the omission. -/
def split : List Bool → Nat × List Bool
  | [] => (0, [])
  | false :: t => (0, t)
  | true :: t => let r := split t; (r.1 + 1, r.2)

def readMatrix (n : Nat) (bits : List Bool) : Graph n :=
  fun i j => bits[(finProdFinEquiv (i,j)).val]?.getD false

def parse (w : List Bool) : Instance :=
  let a := split w
  let b := split a.2
  ⟨a.1, readMatrix a.1 b.2, b.1⟩

def decode (w : List Bool) : Option Instance :=
  if encode (parse w) = w then some (parse w) else none

def language (w : List Bool) : Prop :=
  ∃ a : Instance, encode a = w ∧
    RankAtLeast (empty (a.size * 2)) (output a.graph) (topSystem _) a.threshold

end NPOracle.EmptyIndependent.Raw
