import Theoretical.Rank.RankProgramModel
import Theoretical.Hierarchy.Advice.UniformSATBatchModel

namespace NPOracle.RankTruncation

open BitEmit AdaptiveSATBlocks

open RawSATBatch BitOracleTime SATQueryCertificate Polynomial

abbrev Sample (c : Nat → Nat) := Σ w : List Bool, Transcript (c w.length)

def seed (c : Nat → Nat) (a : Sample c) := beforeInput a.1 a.2

abbrev Family (c : Nat → Nat) := (w : List Bool) → Transcript (c w.length) → Program

variable {c : Nat → Nat} (D : Family c)

def Clocked := Uniform (seed c) (fun z => D z.1 z.2)
def Valid := ∀ w t, (D w t).Valid

def query (w : List Bool) (t : Transcript (c w.length)) (i : Nat) :=
  ThresholdEncoding.unary i ++ beforeInput w t

def toss (c : Nat → Nat) (n : Nat) := c n + 1

def sampleTape {k : Nat} (s : Transcript (k+1)) : Transcript k := (readPair (m := k) (n := 1) s).1

def trial (p : Nat → Nat) (w : List Bool) (s : Transcript (toss c w.length))
    (r : Transcript (p w.length + 1)) :=
  result (D w (sampleTape s)).bottom r (s (Fin.last _))

noncomputable def actual (w : List Bool) (s : Transcript (c w.length)) := (D w s).answer

def overflow (p : Nat → Nat) (w : List Bool) (s : Transcript (c w.length)) :=
  (D w s).reaches (p w.length+1)

/-- What a batch computes on every input and oracle, and how its
uniform tape distribution is related to the abstract computation. -/
def Implements (A : PolynomialSATBatchDecision) (r k : Nat → Nat)
    (ask : (w : List Bool) → Transcript (r w.length) → Fin (k w.length) → List Bool)
    (finish : (w : List Bool) → Transcript (r w.length) → Transcript (k w.length) → Bool) :=
  (∀ n, A.coins.eval n = r n) ∧ ∀ (w : List Bool),
    ∃ e : Transcript (A.coins.eval w.length) ≃ Transcript (r w.length),
    ∀ t, A.batch w t = List.ofFn (ask w (e t)) ∧
    ∀ O, A.output O w t = finish w (e t) (fun i => O (ask w (e t) i))

end NPOracle.RankTruncation
