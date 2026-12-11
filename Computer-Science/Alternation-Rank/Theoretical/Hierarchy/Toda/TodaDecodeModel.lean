import Theoretical.Hierarchy.Toda.TodaPolynomialModel
import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksModel

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Decode

open RawSATBatch BinaryResidue BatchAdvice RawParityWitnessVerifierTM AdaptiveSATBlocks

variable {m n : Nat} {α β : Type}

abbrev Reader (k : Nat) (γ : Type) := Transcript k → γ

def pair (f : Reader m α) (g : Reader n β) : Reader (m+n) (α × β) :=
  fun t => (f (readPair t).1, g (readPair t).2)

def rows (k : Nat) (f : Reader n α) : Reader (k*n) (Fin k → α) :=
  fun t i => f (readTable t i)

/-- Blocks appear by increasing index. Row i starts just after the sum
of the widths of the preceding rows. -/
def table {width : Fin m → Nat} {T : Fin m → Type} (f : ∀ i, Reader (width i) (T i)) :
    Reader (∑ i, width i) (∀ i, T i) :=
  fun t i => f i (fun j => t (finSigmaFinEquiv (n := width) ⟨i,j⟩))

def front (h : m ≤ n) (f : Reader m α) : Reader n α :=
  fun t => f (padCoinPrefix h t)

/-- Count leading ones, including the all-ones code for the maximum. -/
def unary : (k : Nat) → Reader k (Fin (k+1))
  | 0, _ => 0
  | k+1, t => if t 0 then (unary k (Fin.tail t)).succ else 0

/-- The first one separates the padding from a variable-length word.
All zeroes represent the empty word. -/
def address : (k : Nat) → Reader (k+1) (BoundedWord k)
  | 0, _ => ⟨[],le_rfl⟩
  | k+1, t =>
    if t 0 then ⟨List.ofFn (Fin.tail t), by simp⟩
    else
      let w := address k (Fin.tail t)
      ⟨w.val,w.property.trans (Nat.le_succ _)⟩

def one : Reader 1 Bool := fun t => t 0

def bits (n : Nat) : Reader n (Transcript n) := id

noncomputable section

variable (A : PolynomialSATBatchDecision)

def row (n : Nat) : Reader (rowBits A n) (Row A n) :=
  let h := selectedParityFieldWidth n
  let k := adviceTapeCount n (positions A n)
  pair (rows k (pair (rows n (vectorCode h).symm)
    (rows (parityRepeats n h) (bits (A.coins.eval (limit n)))))) (unary (k * positions A n))

def evidence (n : Nat) : Reader (evidenceBits A n) (Evidence A n) :=
  let k := adviceTapeCount n (positions A n)
  let p := positions A n
  let w := width A (limit n)
  let h : k * p + k * (p * w) ≤ evidenceBits A n := by
    change k * p + k * (p * w) ≤ k * p * (1 + w)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  front h (pair (rows k (bits p)) (rows k (rows p (bits w))))

def advice (n : Nat) : Reader (adviceBits A n) (Advice A n) :=
  table (m := wordParityQueryLengthBound n + 1) (width := fun i => rowBits A i.val)
    (T := fun i => Row A i.val) (fun i => row A i.val)

def certificates (n : Nat) : Reader (proofBits A n) (ProofTable A n) :=
  table (m := wordParityQueryLengthBound n + 1) (width := fun i => evidenceBits A i.val)
    (T := fun i => Evidence A i.val) (fun i => evidence A i.val)

def path (n : Nat) :
    Reader (wordParityQueryCountBound n * (2 + proofBits A n)) (Path A n) :=
  let q := wordParityQueryCountBound n
  let h : q + q * (1 + proofBits A n) ≤ q * (2 + proofBits A n) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_two, Nat.add_assoc]
  front h (pair (unary q) (rows q (pair one (certificates A n))))

def claim (n : Nat) : Reader (claimBits A n) (Claim A n) :=
  front (Nat.add_assoc _ _ _).symm.le
    (pair (advice A n) (pair (certificates A n) (rows (rounds A n) (path A n))))

def challenge (n : Nat) : Reader (challengeBits A n) (Challenge A n) :=
  front (Nat.add_le_add_left ((two_mul (proofBits A n)).symm.le) _)
    (pair (address (wordParityQueryLengthBound n)) (pair (certificates A n) (certificates A n)))

def tapes (n : Nat) : Reader (fixedBits A n) (Fin (rounds A n) → ParityAdviceTape n) :=
  rows (rounds A n) (bits (wordParityCoinCountBound n))

end

end NPOracle.TodaExistential.Timed.PaddedBatch.Decode
