import Theoretical.Hierarchy.Toda.TodaBooleanBlocksModel
import Theoretical.Hierarchy.Advice.RandomQueryModel
import Theoretical.Hierarchy.Toda.TodaQuantifierStepModel

namespace NPOracle.TodaExistential.Timed.PaddedBatch

open RawSATBatch BinaryResidue BitOracleTime

/-- A fixed clocked query generator and its polynomial coin budget. -/
structure Source where
  gen : SATQueryCertificate.Generator
  coins : Polynomial Nat

namespace Source

noncomputable section

variable (S : Source)

def copies (n : Nat) := 2 * TodaExistential.rounds n

abbrev Seeds (n : Nat) := Fin (copies n) → Transcript (S.coins.eval n)

def cap (n : Nat) := (RandomQuery.bound S.gen S.coins).eval n

def ask {n : Nat} (x : Transcript n) (t : Transcript (S.coins.eval n)) : BoundedWord (S.cap n) :=
  let w := S.gen.generate (beforeInput (List.ofFn x) t)
  if h : w.length ≤ S.cap n then ⟨w,h⟩ else ⟨[], Nat.zero_le _⟩

def reply {n : Nat} (x : Transcript n) (t : Transcript (S.coins.eval n)) : Bool :=
  wordCircuitParity (S.ask x t).val

def Reduces (L : List Bool → Prop) : Prop :=
  ∀ (n : Nat) (x : Transcript n), 3 * eventCount (Transcript (S.coins.eval n))
    (fun t => S.reply x t ≠ characteristic L (List.ofFn x)) ≤ Fintype.card (Transcript (S.coins.eval n))

def Wins (L : List Bool → Prop) (n : Nat) (s : S.Seeds n) : Prop :=
  ∀ x : Transcript n, majority (fun i => S.reply x (s i)) = characteristic L (List.ofFn x)

def seedBits (n : Nat) := copies n * S.coins.eval n

def seeds (n : Nat) : Decode.Reader (S.seedBits n) (S.Seeds n) :=
  Decode.rows (copies n) (Decode.bits (S.coins.eval n))

end
end Source

end NPOracle.TodaExistential.Timed.PaddedBatch
