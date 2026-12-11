import Theoretical.Rank.RankVerifierTMModel
import Theoretical.Rank.RankComplexityModel

namespace NPOracle.NondeterministicTime

open Turing

abbrev packWitness (input witness : List Bool) : List Bool := RankVerifierTM.pack input witness

abbrev packCertificate (data : List Bool × List Bool) : List Bool := packWitness data.1 data.2

/-- An ordinary deterministic polynomial-time verification algorithm.
The TM₂ receives a self-delimiting input word followed by the witness and
halts with its single decision bit. -/
def PolynomialVerifier (verify : List Bool → List Bool → Bool) : Prop :=
  Nonempty (TM2ComputableInPolyTime packCertificate (fun b : Bool => [b])
    (fun data => verify data.1 data.2))

/-- Polynomially bounded binary witnesses for a deterministic verifier.
The bound is on the original instance length and rejection of longer
witnesses is not required in the interface. -/
def HasPolynomialWitnesses (language : List Bool → Prop) : Prop :=
  ∃ (bound : Polynomial Nat) (verify : List Bool → List Bool → Bool),
    PolynomialVerifier verify ∧ ∀ input,
      language input ↔ ∃ witness : List Bool, witness.length ≤ bound.eval input.length ∧ verify input witness = true

end NPOracle.NondeterministicTime
