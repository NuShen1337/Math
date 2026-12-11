import Theoretical.Hierarchy.Toda.TodaWitnessModel
import Theoretical.Machines.BitOracle.BitQuerySubstitutionModel
import Theoretical.Hierarchy.Advice.ThreeBlockTimeModel
import Theoretical.Machines.BitOracle.BitOracleCountModel

namespace NPOracle.TodaExistential.Timed

/-- The oracle is any one language recognized by a polynomially clocked
witness machine. Calls may depend on all earlier answers. -/
def InBPPNP (L : List Bool → Prop) :=
  ∃ O, InNP O ∧ BitQuerySubstitution.RandomizedWith O L

def InSigmaThree (L : List Bool → Prop) :=
  ThreeBlockTime.Defines true (BitOracleTime.characteristic L)

def InPiThree (L : List Bool → Prop) :=
  ThreeBlockTime.Defines false (BitOracleTime.characteristic L)

open BitOracleTime BitQuerySubstitution

def EventuallyDecideNP (L : List Bool → Prop) :=
  ∃ O, InNP O ∧ ∃ (cut : Nat) (M : Machine) (coins time : Polynomial Nat),
    ∀ w : List Bool, cut ≤ w.length →
      ∃ out : Transcript (coins.eval w.length) → Bool,
        (∀ t, Returns M (characteristic O) (RawSATBatch.beforeInput w t) [out t] (time.eval w.length)) ∧
        3 * eventCount (Transcript (coins.eval w.length)) (fun t => out t ≠ characteristic L w) ≤
          Fintype.card (Transcript (coins.eval w.length))

/-- Every successful random tape produces the full integer, in binary. -/
def EventuallyExactNP (f : List Bool → Nat) :=
  ∃ O, InNP O ∧ ∃ (cut : Nat) (M : Machine) (coins time : Polynomial Nat),
    ∀ w : List Bool, cut ≤ w.length →
      ∃ out : Transcript (coins.eval w.length) → List Bool,
        (∀ t, Returns M (characteristic O) (RawSATBatch.beforeInput w t) (out t) (time.eval w.length)) ∧
        3 * eventCount (Transcript (coins.eval w.length)) (fun t => BitOracleCount.decode (out t) ≠ f w) ≤
          Fintype.card (Transcript (coins.eval w.length))

end NPOracle.TodaExistential.Timed
