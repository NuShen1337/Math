import Theoretical.Rank.ActualRankEncodingModel
import Theoretical.Machines.Circuits.CircuitWorkModel

namespace NPOracle.ActualRankEncoding

def allWithWork {α : Type} (test : α → Bool × Nat) : List α → Bool × Nat
  | [] => (true, 0)
  | a :: rest =>
    let first := test a
    let tail := allWithWork test rest
    (first.1 && tail.1, first.2 + tail.2)

def respectsWithWork (I : Instance) : Bool × Nat :=
  allWithWork (fun i => allWithWork (fun a => allWithWork (fun b =>
    let p := binaryTranscript i.val a.val
    let q := binaryTranscript i.val b.val
    let left := (I.localCircuit i).evalWithWork p
    let right := (I.localCircuit i).evalWithWork q
    let okay := CertificateVerifier.implies (CertificateVerifier.localTest I.signs i p q)
      (CertificateVerifier.implies left.1 right.1)
    (okay, left.2 + right.2 + i.val + 1)) (List.finRange (2 ^ i.val)))
    (List.finRange (2 ^ i.val))) (List.finRange I.queries)

def certifiedWithWork (I : Instance) (v : Transcript I.queries) : Bool × Nat :=
  allWithWork (fun i =>
    let answer := (I.localCircuit i).evalWithWork (history v i)
    (CertificateVerifier.implies (v i) answer.1, answer.2)) (List.finRange I.queries)

def pairWithWork {n : Nat} (G : CertificateVerifier.Signs n) (a b : Transcript n) : Bool × Nat :=
  allWithWork (fun i =>
    (CertificateVerifier.implies (a i)
      (CertificateVerifier.implies (CertificateVerifier.localTest G i (history a i) (history b i)) (b i)),
      i.val + 1)) (List.finRange n)

def alternatingWithWork (I : Instance) (v : Fin (I.threshold + 1) → Transcript I.queries) : Bool × Nat :=
  allWithWork (fun i =>
    let left := I.outputCircuit.evalWithWork (v i.castSucc)
    let right := I.outputCircuit.evalWithWork (v i.succ)
    (Bool.xor left.1 right.1, left.2 + right.2)) (List.finRange I.threshold)

def rowWithWork (I : Instance) (v : Fin (I.threshold + 1) → Transcript I.queries)
    (i : Fin (I.threshold + 1)) : Bool × Nat :=
  let legal := certifiedWithWork I (v i)
  let pairs := allWithWork (fun j =>
    if i < j then pairWithWork I.signs (v i) (v j) else (true, 0)) (List.finRange (I.threshold + 1))
  (legal.1 && pairs.1, legal.2 + pairs.2)

/-- The counter charges circuit node visits, zero-word positions, and the
comparison slots in the history and certificate loops. -/
def witnessWithWork (I : Instance) (bits : List Bool) : Bool × Nat :=
  if I.threshold < 2 ^ I.queries ∧ bits.length = (I.threshold + 1) * I.queries then
    let v : Fin (I.threshold + 1) → Transcript I.queries := ThresholdEncoding.readTable bits
    let zero := (List.finRange I.queries).all (fun i => !(v 0 i))
    let alternating := alternatingWithWork I v
    let rows := allWithWork (rowWithWork I v) (List.finRange (I.threshold + 1))
    (zero && alternating.1 && rows.1, I.queries + alternating.2 + rows.2)
  else (false, 0)

def checkInstanceWithWork (I : Instance) (bits : List Bool) : Bool × Nat :=
  let conforms := respectsWithWork I
  if conforms.1 then
    let witness := witnessWithWork I bits
    (witness.1, conforms.2 + witness.2)
  else (false, conforms.2)

def checkEncodingWithWork (input witness : List Bool) : Bool × Nat :=
  match readInstance input with
  | some I => checkInstanceWithWork I witness
  | none => (false, 0)

def respectsBudget (queries nodes : Nat) : Nat :=
  queries * (2 ^ queries * (2 ^ queries * (6 * nodes + queries + 1)))

def witnessBudget (queries nodes rows : Nat) : Nat :=
  queries + rows * (6 * nodes) + rows * (queries * (3 * nodes) + rows * (queries * (queries + 1)))

def verifierBudget (inputLength : Nat) : Nat :=
  respectsBudget inputLength inputLength + witnessBudget inputLength inputLength (2 ^ inputLength)

end NPOracle.ActualRankEncoding
