import Theoretical.Hierarchy.Advice.PrefixFinderModel
import Theoretical.Hierarchy.Advice.PrefixRetryModel

namespace NPOracle.PrefixSearch

open BitOracleTime BitQuerySubstitution RawSATBatch SATQueryCertificate

def verdict (R : Task) (w c : List Bool) := if R.check w c then c.head? else none

/-- The final verifier has no random input. It receives the complete
certificate, including the proposed answer bit. -/
def Verifiable (R : Task) : Prop :=
  ∃ (M : Machine) (time : Polynomial Nat), ∀ w c : List Bool,
    c.length = R.width w →
      Returns M answerBit (frame (frame w c) []) (verdict R w c).toList (time.eval w.length)

/-- A polynomially clocked trial with an explicit retry symbol. The
empty output requests another independent trial. Either singleton is
a final answer. -/
def RestartSAT (L : List Bool → Prop) : Prop :=
  ∃ (M : Machine) (coins time : Polynomial Nat), ∀ w : List Bool,
    ∃ result : Transcript (coins.eval w.length) → Option Bool,
      (∀ t, Returns M answerBit (beforeInput w t) (result t).toList (time.eval w.length)) ∧
      (∀ t, result t = none ∨ result t = some (characteristic L w)) ∧
      3 * eventCount (Transcript (coins.eval w.length)) (fun t => result t = none) ≤
        Fintype.card (Transcript (coins.eval w.length))

/-- Both directions have certificates with a deterministic SAT verifier.
The language asking for an extension is required to belong to PH. -/
def Certified (L : List Bool → Prop) : Prop :=
  ∃ R : Task, R.Defines L ∧ Verifiable R ∧ TodaExistential.Timed.InPH R.extendible

end NPOracle.PrefixSearch
