import Theoretical.Machines.SAT.SATQueryCertificateModel
import Theoretical.Rank.RankHeaderTMModel

namespace NPOracle.SATQueryCertificate.ProgramRank

open Turing ThresholdEncoding

structure Instance where
  queries : Nat
  signs : CertificateVerifier.Signs queries
  localProgram : Fin queries → List Bool
  outputCircuit : BooleanCircuit queries
  threshold : Nat

/-- Local programs are length-delimited. The remaining fields use the
same sign tables, output circuit, and threshold as actual rank. -/
def readProgram (bits : List Bool) : Option (List Bool × List Bool) := do
  let (length, tail) ← readUnary bits
  if length ≤ tail.length then some (tail.take length,tail.drop length) else none

def encodeProgram (program : List Bool) : List Bool := unary program.length ++ program

def readInstance (bits : List Bool) : Option Instance := do
  let h ← RankHeaderTM.readHeader bits
  let (locals, suffix) ← ActualRankEncoding.readFields (fun _ : Fin h.queries => readProgram) h.circuits
  let (output, threshold) ← ActualRankEncoding.readCircuit h.queries suffix
  pure ⟨h.queries, readSigns h.queries h.signs, locals, output, readNat threshold⟩

def encodeInstance (I : Instance) : List Bool :=
  unary I.queries ++ encodeSigns I.signs ++
    ActualRankEncoding.encodeFields (fun i => encodeProgram (I.localProgram i)) ++
    ActualRankEncoding.encodeCircuit I.outputCircuit ++ encodeNat I.threshold

def localWord (G : Generator) (I : Instance) (i : Fin I.queries) (h : History i) : List Bool :=
  G.query (I.localProgram i) (List.ofFn h)

def system (G : Generator) (I : Instance) : System I.queries :=
  fun i h => CircuitSATGeneratorTM.SAT (localWord G I i h)

def Accepts (G : Generator) (I : Instance) : Prop :=
  Respects I.signs.graph (system G I) ∧
    RankAtLeast I.signs.graph I.outputCircuit.eval (system G I) I.threshold

def Language (G : Generator) (bits : List Bool) : Prop :=
  ∃ I, readInstance bits = some I ∧ Accepts G I

def YES (G : Generator) (I : Instance) (i : Fin I.queries) (h : History i) : Prop :=
  let word := localWord G I i h
  let limit := G.queryClock.eval (frame (I.localProgram i) (List.ofFn h)).length
  ∃ q w, read word = some q ∧ w.length = q.width ∧ w.length ≤ limit ∧
    Nonempty (TM2OutputsInTime RawCircuitTM.machine (verificationInput q w) (some [true]) (checkClock limit))

def NO (G : Generator) (I : Instance) (i : Fin I.queries) (h : History i) : Prop :=
  let word := localWord G I i h
  read word = none ∨ ∃ q, read word = some q ∧ ∀ w : List Bool, w.length = q.width →
    Nonempty (TM2OutputsInTime RawCircuitTM.machine (verificationInput q w) (some [false]) (checkClock word.length))

end NPOracle.SATQueryCertificate.ProgramRank
