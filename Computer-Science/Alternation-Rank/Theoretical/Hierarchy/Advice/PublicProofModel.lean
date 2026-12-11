import Theoretical.Hierarchy.Advice.ShiftBatchModel
import Theoretical.Hierarchy.Advice.AdviceTableModel

namespace NPOracle.TodaExistential.Timed

open BitEmit BitOracleTime SATQueryCertificate RawSATBatch AdaptiveSATBlocks

namespace ShiftBatch

variable (P : AdviceTable) (B : ShiftBatch)

/-- Every row allows a proof of the true answer. A row can also
accept proofs of false answers. Correctness separately supplies an
exact row for each length. -/
def Covering (O : List Bool → Prop) : Prop :=
  ∀ m (a : P.RowsAt m) (w : List Bool), w.length ≤ m →
    ∃ y, P.check m a w (characteristic O w) y = true

def permitted (cap : Nat → Nat) : Prop :=
  ∀ w x y i, (B.ask w x y i).length ≤ cap w.length

def firstBits (cap : Nat → Nat) (n : Nat) := B.first n + P.length (cap n)

def lastBits (cap : Nat → Nat) (n : Nat) :=
  B.second n + (B.count n + B.count n * P.proofSize.eval (cap n))

def certified (m : Nat) (a : P.RowsAt m) (w : List Bool)
    (x : Transcript (B.first w.length)) (y : Transcript (B.second w.length))
    (r : Transcript (B.count w.length)) (z : Transcript (B.count w.length * P.proofSize.eval m)) :=
  (List.ofFn (fun i => P.check m a (B.ask w x y i) (r i) (readTable z i))).all id

/-- The existential player supplies the public row. The universal
player chooses the second block and any certified answer vector. -/
def simulate (cap : Nat → Nat) (b : Bool) (w : List Bool)
    (u : Transcript (firstBits P B cap w.length))
    (v : Transcript (lastBits P B cap w.length)) : Bool :=
  let n := w.length
  let m := cap n
  let l := B.count n * P.proofSize.eval m
  let left := readPair (m := B.first n) (n := P.length m) u
  let right := readPair (m := B.second n) (n := B.count n + l) v
  let data := readPair (m := B.count n) (n := l) right.2
  !(certified P B m left.2 w left.1 right.1 data.1 data.2) || B.read n b data.1

end ShiftBatch

end NPOracle.TodaExistential.Timed
