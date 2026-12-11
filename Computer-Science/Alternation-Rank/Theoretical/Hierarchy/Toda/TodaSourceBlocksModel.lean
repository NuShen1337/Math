import Theoretical.Hierarchy.Toda.TodaSourceModel

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Source

open RawSATBatch BinaryResidue BitOracleTime

noncomputable section

variable (S : Source)

def guessBits (w : Nat → Nat) (n : Nat) := copies n * (1 + w (S.cap n))

def readGuesses (n k : Nat) :=
  Decode.rows (copies n) (Decode.pair Decode.one (Decode.bits k))

/-- Each row claims one query result. A majority must support the
requested answer and every row must pass its own test. -/
def combine {n k : Nat} (test : Fin (copies n) → Bool → Transcript k → Bool) (b : Bool)
    (u : Transcript (copies n * (1 + k))) : Bool :=
  let rows := readGuesses n k u
  (majority (fun i => (rows i).1) == b) &&
    (List.finRange (copies n)).all (fun i => test i (rows i).1 (rows i).2)

variable (A : PolynomialSATBatchDecision)

def directBits (n : Nat) := S.seedBits n + adviceBits A (S.cap n)

def direct (F : ∀ m, FieldEncoding m) {n : Nat} (a : Transcript (S.directBits A n))
    (x : Transcript n) (b : Bool) (u : Transcript (S.guessBits (proofBits A) n)) : Bool :=
  let data := Decode.pair (S.seeds n) (Decode.advice A (S.cap n)) a
  combine (n := n) (k := proofBits A (S.cap n))
    (fun i bit w => verify A F data.2 (Layout.target (S.ask x (data.1 i))) bit
      (Decode.certificates A (S.cap n) w)) b u

def CertifiesBoth (F : ∀ m, FieldEncoding m) (L : List Bool → Prop) : Prop :=
  ∀ n, ∃ a : Transcript (S.directBits A n), ∀ (x : Transcript n) (b : Bool),
    (∃ u, S.direct A F a x b u = true) ↔ b = characteristic L (List.ofFn x)

variable {A} (D : Layout A)

def checkedBits (n : Nat) := S.seedBits n + D.size.eval (S.cap n)

def refuteBits (n : Nat) := copies n * D.size.eval (S.cap n)

def checked (F : ∀ m, FieldEncoding m) {n : Nat} (a : Transcript (S.checkedBits D n))
    (x : Transcript n) (b : Bool) (u : Transcript (S.guessBits D.size.eval n))
    (v : Transcript (S.refuteBits D n)) : Bool :=
  let data := Decode.pair (S.seeds n) (Decode.bits (D.size.eval (S.cap n))) a
  let tests := Decode.rows (copies n) (Decode.bits (D.size.eval (S.cap n))) v
  combine (n := n) (k := D.size.eval (S.cap n))
    (fun i bit w => D.test F data.2 (S.ask x (data.1 i)) bit w (tests i)) b u

def CheckedBoth (F : ∀ m, FieldEncoding m) (L : List Bool → Prop) : Prop :=
  ∀ n, ∃ a : Transcript (S.checkedBits D n), ∀ (x : Transcript n) (b : Bool),
    ((∃ u, ∀ v, S.checked D F a x b u v = true) ↔ b = characteristic L (List.ofFn x)) ∧
    ((∀ u, ∃ v, S.checked D F a x (!b) u v = false) ↔ b = characteristic L (List.ofFn x))

end

end NPOracle.TodaExistential.Timed.PaddedBatch.Source
