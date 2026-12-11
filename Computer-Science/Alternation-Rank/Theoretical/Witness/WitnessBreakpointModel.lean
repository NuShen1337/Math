import Theoretical.Witness.LayerQueryModel
import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksModel
import Theoretical.Machines.Core.ThresholdEncodingModel

namespace NPOracle.WitnessBreakpoint

open OracleDiagonal AdaptiveSATBlocks ThresholdEncoding

variable {q b : Nat}

def address (i : Fin q) (h : History i) (y : Transcript b) : Word :=
  unary q ++ unary i.val ++ List.ofFn h ++ List.ofFn y

def system (O : Oracle) (q b : Nat) : System q :=
  fun i h => ∃ y : Transcript b, O (address i h y) = true

def request (x : Transcript q) (z : Transcript (q*b)) (i : Fin q) :=
  address i (history x i) (readTable z i)

def branch (x : Transcript q) (z : Transcript (q*b)) : List (Word × Bool) :=
  ((List.finRange q).filter x).map fun i => (request x z i,true)

def allowed (q b cut : Nat) (br : List (Word × Bool)) :=
  ∃ (x : Transcript q) (z : Transcript (q*b)), cut ≤ binaryValue x ∧ br = branch x z

def accepts (cut : Nat) (x answers : Transcript q) :=
  cut ≤ binaryValue x ∧ ∀ i, x i = true → answers i = true

end NPOracle.WitnessBreakpoint
