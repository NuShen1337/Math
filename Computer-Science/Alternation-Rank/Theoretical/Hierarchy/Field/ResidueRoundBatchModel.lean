import Theoretical.Hierarchy.Field.ResidueRoundModel
import Theoretical.Hierarchy.Field.RawResidueQueryModel

namespace NPOracle.BinaryResidue.Rounds

open LocalArithmetization

variable {h r : Nat}

def question (p : Coefficients h) (cs : List Constraint)
    (nodes : Fin (degreeBound cs+1) → Coefficients h) (history : List (Coefficients h))
    (tape : Fin r → Coefficients h) (i : Fin r) (j : Fin (degreeBound cs+1)) (bit : Fin h) :=
  rawResidueQuery (r-(i.val+1)) p bit cs (past history tape i ++ [nodes j])

def answer {degree : Nat} (replies : Fin r → Fin (degree+1) → Fin h → Bool) :
    Fin r → Fin (degree+1) → Coefficients h :=
  fun i j => (vectorCode h).symm (replies i j)

end NPOracle.BinaryResidue.Rounds
