import Paper.EmptyIndependentModel
import Theoretical.Machines.Core.ThresholdEncodingModel

namespace NPOracle.EmptyIndependent

variable {n : Nat}

def matrix (H : Graph n) : Transcript (n * n) := fun i =>
  H (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

structure Instance where
  size : Nat
  graph : Graph size
  threshold : Nat

def encode (a : Instance) : List Bool :=
  ThresholdEncoding.unary a.size ++
    (ThresholdEncoding.unary a.threshold ++ List.ofFn (matrix a.graph))

end NPOracle.EmptyIndependent
