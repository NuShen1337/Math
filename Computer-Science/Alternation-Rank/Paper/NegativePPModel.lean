import Paper.NegativeSharpModel
import Theoretical.Machines.BitOracle.BitOracleCountModel
import Theoretical.Hierarchy.Toda.TodaSharpBitsModel
import Theoretical.Machines.SAT.RawSATBatchModel

namespace NPOracle.NegativeSharp

open BitEmit RawSATBatch TodaExistential.Timed BitOracleCount

/-- Strict majority on a polynomial-length tape of fair bits. -/
def InPP (L : List Bool → Prop) : Prop :=
  ∃ (p : Polynomial Nat) (test : (w : List Bool) → Transcript (p.eval w.length) → Bool),
    Tests (fun z : Σ w : List Bool, Transcript (p.eval w.length) => beforeInput z.1 z.2)
      (fun z => test z.1 z.2) ∧
    ∀ w, L w ↔ Fintype.card (Transcript (p.eval w.length)) <
      2 * eventCount _ (fun t => test w t = true)

def instanceWord (u : List Bool) := (CountAccess.argument u).take (CountAccess.index u)
def cutWord (u : List Bool) := (CountAccess.argument u).drop (CountAccess.index u)

def threshold (D : Output) (u : List Bool) :=
  u = SATQueryCertificate.frame (instanceWord u) (cutWord u) ∧
    decode (cutWord u) ≤ flips D (instanceWord u)

end NPOracle.NegativeSharp
