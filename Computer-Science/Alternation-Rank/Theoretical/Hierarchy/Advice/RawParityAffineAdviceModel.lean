import Theoretical.Hierarchy.Advice.RawParityAffineModel
import Theoretical.Hierarchy.Field.AffineBatchAdviceModel
import Theoretical.Hierarchy.Advice.BatchSATCertificateModel

namespace NPOracle.RawParityWitnessVerifierTM

open BinaryResidue LocalArithmetization

/-- The supplied SAT simulator generates all its queries before seeing
their answers. Every SAT circuit has the same padded witness width. -/
structure ParityBatchSimulator (Tape : Type) (width slots : Nat) where
  query : List Bool → Tape → Fin slots → BooleanCircuit width
  output : List Bool → Tape → (Fin slots → Bool) → Bool

def pointSATQueries {h w q : Nat} {Tape : Type} (n : Nat) (modulus : Coefficients h)
    (encoding : Coefficients h ≃ Residue modulus) (sim : ParityBatchSimulator Tape w q)
    (point : Fin n → Residue modulus) (tape : Tape) (slot : Fin (h * q)) : BooleanCircuit w :=
  let pair := finProdFinEquiv.symm slot
  sim.query (parityPointQuery n modulus (fun i => encoding.symm (point i)) pair.1) tape pair.2

def pointSATResponse {h w q : Nat} {Tape : Type} (n : Nat) (modulus : Coefficients h)
    (encoding : Coefficients h ≃ Residue modulus) (sim : ParityBatchSimulator Tape w q)
    (point : Fin n → Residue modulus) (tape : Tape) (answer : Fin (h * q) → Bool) : Residue modulus :=
  encoding (unpackParityPoint (fun i => sim.output (parityPointQuery n modulus (fun j => encoding.symm (point j)) i) tape
    (fun k => answer (finProdFinEquiv (i, k)))))

end NPOracle.RawParityWitnessVerifierTM
