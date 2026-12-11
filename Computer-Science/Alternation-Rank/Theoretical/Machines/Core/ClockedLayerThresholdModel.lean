import Theoretical.Machines.Core.ClockedVerifierModel
import Theoretical.Witness.OrderedLayerModel

namespace NPOracle.OracleDiagonal.ClockedLayerThreshold

inductive State where
  | accept
  | reject
  | guess (remaining : Nat) (written : Word)

def markAddress (q cut : Nat) (bits : Word) : Word :=
  List.replicate q true ++ false :: (List.ofFn (binaryTranscript q (cut - 1)) ++ bits)

def step (q cut : Nat) : ClockedVerifier.Program State
  | .accept => .halt true
  | .reject => .halt false
  | .guess 0 bits => .ask (markAddress q cut bits) .accept .reject
  | .guess (n + 1) bits => .choose (.guess n (bits ++ [true])) (.guess n (bits ++ [false]))

def initial (q cut : Nat) : State :=
  if cut = 0 then .accept else if cut < 2 ^ q then .guess (4 * q) [] else .reject

def query (q cut : Nat) : LayerQuery :=
  ClockedVerifier.query (step q cut) (4 * q + 1) (6 * q + 1) (initial q cut)

end NPOracle.OracleDiagonal.ClockedLayerThreshold
