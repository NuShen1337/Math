import Theoretical.Hierarchy.Toda.TodaH1Model

namespace NPOracle.TodaExistential.Timed

open BitOracleTime SATQueryCertificate

/-- Deterministic polynomial time with one fixed NP oracle. The
machine must terminate on every bit string, including malformed inputs. -/
def InPNP (K : List Bool → Prop) :=
  ∃ O, InNP O ∧ ∃ (M : Machine) (time : Polynomial Nat),
    ComputesIn M O time (fun u => [characteristic K u])

/-- The witness formulation of NP with an NP oracle. The deterministic
oracle predicate receives the length-delimited input and the witness. -/
def InSigmaTwo (L : List Bool → Prop) :=
  ∃ K, InPNP K ∧ ∃ p : Polynomial Nat, ∀ w : List Bool,
    L w ↔ ∃ t : Transcript (p.eval w.length), K (frame w (List.ofFn t))

def InPiTwo (L : List Bool → Prop) := InSigmaTwo (fun w => ¬ L w)

/-- A single language for both proposed answers. -/
def answerLanguage (L : List Bool → Prop) (u : List Bool) :=
  u.headD false = characteristic L u.tail

end NPOracle.TodaExistential.Timed
