import Theoretical.Hierarchy.Field.AffineLocalArithmetizationModel
import Theoretical.Machines.Core.FixedBatchAdviceModel
import Mathlib.Logic.Equiv.Fin.Basic

namespace NPOracle.LocalArithmetization

variable {F Tape Q : Type} [Field F] {n d q : Nat}

/-- A fixed slot corresponds to one nonzero interpolation node and one
query of the simulator used at that node. -/
def affineBatchQueries (nodes : Fin (d + 1) → F)
    (queries : Fin (d + 1) → (Fin n → F) → Tape → Fin q → Q)
    (x : Fin n → F) (sample : (Fin n → F) × Tape) (slot : Fin ((d + 1) * q)) : Q :=
  let pair := finProdFinEquiv.symm slot
  queries pair.1 (fun i => x i + nodes pair.1 * sample.1 i) sample.2 pair.2

/-- Read all local query blocks from the single combined answer vector and
interpolate their reconstructed field values at the point zero. -/
noncomputable def affineBatchOut (nodes : Fin (d + 1) → F)
    (respond : Fin (d + 1) → (Fin n → F) → Tape → (Fin q → Bool) → F)
    (readBit : F → Bool) (x : Fin n → F) (sample : (Fin n → F) × Tape)
    (answers : Fin ((d + 1) * q) → Bool) : Bool :=
  readBit (recoverFromLine nodes
    (fun j u tape => respond j u tape (fun pos => answers (finProdFinEquiv (j, pos))))
    x sample.1 sample.2)

end NPOracle.LocalArithmetization
