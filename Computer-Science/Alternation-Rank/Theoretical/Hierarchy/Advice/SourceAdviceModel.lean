import Theoretical.Hierarchy.Toda.TodaSourceBlocksModel
import Theoretical.Hierarchy.Advice.AdviceTableModel

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Source

open BitEmit RawSATBatch BinaryResidue BitOracleTime BitOracleCount AdaptiveSATBlocks

variable (S : Source) (P : AdviceTable)

noncomputable section

def adviceSize (n : Nat) := S.seedBits n + P.length (S.cap n)
def proofSize (n : Nat) := S.guessBits P.proofSize.eval n

/-- The same advice supplies the outer reduction tapes and every padded
row that can be referenced by the reduction on this length. -/
def certify {n : Nat} (x : Transcript n) (advice : Transcript (S.adviceSize P n)) (guess : Bool)
    (witness : Transcript (S.proofSize P n)) : Bool :=
  let data := readPair (m := S.seedBits n) (n := P.length (S.cap n)) advice
  combine (n := n) (k := P.proofSize.eval (S.cap n))
    (fun i => P.check (S.cap n) data.2 (S.ask x (S.seeds n data.1 i)).val) guess witness

def Valid (L : List Bool → Prop) := ∀ n : Nat, ∃ a : Transcript (S.adviceSize P n),
  ∀ (x : Transcript n) b, (∃ y, S.certify P x a b y = true) ↔ b = characteristic L (List.ofFn x)

end

end NPOracle.TodaExistential.Timed.PaddedBatch.Source
