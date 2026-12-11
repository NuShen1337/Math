import Theoretical.Machines.SAT.RawSATBatchModel
import Theoretical.Hierarchy.Advice.RepeatedOracleModel
import Mathlib.Data.ZMod.Basic

namespace NPOracle.AdaptiveSATBlocks

/-- Dimensions of a fixed adaptive SAT computation. All three quantifier
blocks are ordinary fixed-length binary strings. -/
structure Layout where
  coins : Nat
  calls : Nat
  witness : Nat

abbrev Layout.half (s : Layout) : Nat := s.coins + 100
abbrev Layout.copies (s : Layout) : Nat := 2 * s.half
abbrev Layout.shifts (s : Layout) : Nat := s.copies * s.coins + 1
abbrev Layout.slots (s : Layout) : Nat := s.copies * s.calls
def Layout.tapeSize (s : Layout) : Nat := s.copies * s.coins
def Layout.firstSize (s : Layout) : Nat := s.shifts * s.tapeSize
def Layout.secondSize (s : Layout) : Nat :=
  s.tapeSize + (s.shifts * s.slots + s.shifts * (s.slots * s.witness))
def Layout.thirdSize (s : Layout) : Nat := s.shifts + (s.slots + s.witness)

abbrev Coin := Multiplicative (ZMod 2)
abbrev Tape (d : Nat) := Fin d → Coin
abbrev Tapes (s : Layout) := Fin s.copies → Tape s.coins
abbrev Query (s : Layout) := Tape s.coins → (i : Fin s.calls) → History i → List Bool
abbrev Output (s : Layout) := Tape s.coins → Transcript s.calls → Bool

def readTable {m n : Nat} (bits : Transcript (m * n)) (i : Fin m) (j : Fin n) : Bool :=
  bits (finProdFinEquiv (i, j))

def readPair {m n : Nat} (bits : Transcript (m + n)) : Transcript m × Transcript n :=
  (fun i => bits (i.castAdd n), fun j => bits (j.natAdd m))

def coinCode : Fin 2 ≃ Coin :=
  (Equiv.refl (ZMod 2)).trans Multiplicative.ofAdd

def tapeWord {d : Nat} (tape : Tape d) : List Bool :=
  List.ofFn fun i => finTwoEquiv (coinCode.symm (tape i))

open SATQueryCertificate Polynomial in
noncomputable def uniformLayout (G : Generator) (coins calls : Polynomial Nat) (length : Nat) : Layout :=
  ⟨coins.eval length, calls.eval length,
    G.queryClock.eval (4 * length + 2 * coins.eval length + calls.eval length + 3)⟩

open SATQueryCertificate in
noncomputable def uniformQuery (G : Generator) (coins calls : Polynomial Nat) (input : List Bool) :
    Query (uniformLayout G coins calls input.length) :=
  fun tape _ past => G.query (frame input (tapeWord tape)) (List.ofFn past)

def readTapes (s : Layout) (bits : Transcript s.tapeSize) : Tapes s :=
  fun copy i => coinCode (finTwoEquiv.symm (readTable bits copy i))

def readShifts (s : Layout) (bits : Transcript s.firstSize) : Fin s.shifts → Tapes s :=
  fun j => readTapes s (readTable bits j)

abbrev Universal (s : Layout) :=
  Tapes s × (Fin s.shifts → Transcript s.slots) × (Fin s.shifts → Fin s.slots → Transcript s.witness)

def readUniversal (s : Layout) (bits : Transcript s.secondSize) : Universal s :=
  let (tape, rest) := readPair (m := s.tapeSize) (n := s.shifts * s.slots + s.shifts * (s.slots * s.witness)) bits
  let (traces, witnesses) := readPair (m := s.shifts * s.slots) (n := s.shifts * (s.slots * s.witness)) rest
  (readTapes s tape, readTable traces, fun j => readTable (readTable witnesses j))

/-- A set bit selects its index. The all-zero mask leaves the option
empty. More than one set bit selects the first index. -/
def selected {n : Nat} (mask : Transcript n) : Option (Fin n) :=
  (List.finRange n).find? mask

abbrev Response (s : Layout) := Fin s.shifts × Option (Fin s.slots × Transcript s.witness)

def readResponse (s : Layout) (bits : Transcript s.thirdSize) : Response s :=
  let (choice, rest) := readPair (m := s.shifts) (n := s.slots + s.witness) bits
  let (refute, witness) := readPair (m := s.slots) (n := s.witness) rest
  ((selected choice).getD ⟨0, Nat.zero_lt_succ _⟩, (selected refute).map fun i => (i, witness))

def verify (s : Layout) (query : Query s) (tapes : Tapes s)
    (i : Fin s.slots) (past : History i) (witness : Transcript s.witness) : Bool :=
  let place := finProdFinEquiv.symm i
  (RawSATBatch.paddedCircuit s.witness (query (tapes place.1) place.2 (repeatedHistory i past))).eval witness

def report (s : Layout) (out : Output s) (tapes : Tapes s) (x : Transcript s.slots) : Bool :=
  decide (s.half < (List.ofFn fun copy => out (tapes copy) (repeatedTranscript x copy)).count true)

def check (s : Layout) (query : Query s) (out : Output s)
    (first : Transcript s.firstSize) (second : Transcript s.secondSize) (third : Transcript s.thirdSize) : Bool :=
  let shifts := readShifts s first
  let (r, x, w) := readUniversal s second
  let (j, refute) := readResponse s third
  let shifted := r * shifts j
  report s out shifted (x j) ||
    !(List.finRange s.slots).all (fun i => !(x j i) || verify s query shifted i (history (x j) i) (w j i)) ||
    match refute with
    | none => false
    | some (i, candidate) => !(x j i) && verify s query shifted i (history (x j) i) candidate

end NPOracle.AdaptiveSATBlocks
