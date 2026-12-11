import Theoretical.Hierarchy.Field.ResidueRoundBatchModel
import Theoretical.Hierarchy.Advice.UniformParityLineModel

namespace NPOracle.RawParityWitnessVerifierTM.UniformCheck

open BinaryResidue LocalArithmetization BinarySumCheckField
  BitEmit SATQueryCertificate

abbrev degree (n : Nat) := degreeBound (parityConstraints n)
abbrev bits (n : Nat) := width (parityTailWidth n) (degreeBound (parityConstraints n))
def coins (n : Nat) := parityTailWidth n * bits n
def slots (n : Nat) := (parityTailWidth n * (degreeBound (parityConstraints n) + 1)) * bits n
def modulus (n : Nat) : Coefficients (bits n) := (checkerModulus (parityTailWidth n) (degreeBound (parityConstraints n))).getD (fun _ => 0)
def nodes (n : Nat) := selectNonzeroNodes (bits n) (degreeBound (parityConstraints n))

def tapeEquiv (n : Nat) : Transcript (coins n) ≃ (Fin (parityTailWidth n) → Coefficients (bits n)) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => (vectorCode _).symm))

def history (w : List Bool) := w.map (encodedBit (bits w.length))

def query (w : List Bool) (tape : Transcript (coins w.length)) (slot : Fin (slots w.length)) :=
  let p := finProdFinEquiv.symm slot
  let ij := finProdFinEquiv.symm p.1
  Rounds.question (modulus w.length) (parityConstraints w.length) (nodes w.length)
    (history w) (tapeEquiv w.length tape) ij.1 ij.2 p.2

def post (w : List Bool) (tape : Transcript (coins w.length)) (claim : Bool)
    (answers : Transcript (slots w.length)) :=
  Rounds.verify (modulus w.length) (parityConstraints w.length) (nodes w.length)
    (history w) (tapeEquiv w.length tape)
    (Rounds.answer fun i j k => answers (finProdFinEquiv (finProdFinEquiv (i,j),k)))
    (encodedBit (bits w.length) claim)

/-- The original word is the first query. Every remaining query is
fixed by the word and the public random tape. -/
def run (w : List Bool) (candidate : List Bool → Bool) (tape : Transcript (coins w.length)) :=
  post w tape (candidate w) (fun j => candidate (query w tape j))

abbrev Input := Σ w : List Bool, Transcript (coins w.length)
abbrev Output := Σ a : Input, Bool × Transcript (slots a.1.length)
def seed (a : Input) := frame a.1 (List.ofFn a.2)
def reply (a : Output) := frame (seed a.1) (a.2.1 :: List.ofFn a.2.2)
def count (a : Input) := slots a.1.length

def Timed : Prop :=
  Counts (id : List Bool → List Bool) (fun w => coins w.length) ∧
  Counts (id : List Bool → List Bool) (fun w => slots w.length) ∧
  Writes (rowInput seed count) (fun z => query z.1.1 z.1.2 z.2) ∧
  Tests reply (fun z => post z.1.1 z.1.2 z.2.1 z.2.2)

end NPOracle.RawParityWitnessVerifierTM.UniformCheck
