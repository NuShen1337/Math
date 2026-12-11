import Theoretical.Hierarchy.Advice.RawParityDecisionTapeModel
import Theoretical.Hierarchy.Advice.RawParityDecisionBoundsModel
import Theoretical.Hierarchy.Advice.CertifiedOracleCheckerModel

namespace NPOracle.BinaryResidue

abbrev BoundedWord (limit : Nat) := {bits : List Bool // bits.length ≤ limit}

def boundedWordEquiv (limit : Nat) : (Σ len : Fin (limit + 1), Fin len.val → Bool) ≃ BoundedWord limit := by
  let e : (Σ len : Fin (limit + 1), Fin len.val → Bool) ≃ {p : Σ len : Nat, Fin len → Bool // p.1 ≤ limit} :=
    ⟨fun parts => ⟨⟨parts.1.val, parts.2⟩, Nat.le_of_lt_succ parts.1.isLt⟩,
      fun parts => ⟨⟨parts.val.1, Nat.lt_succ_of_le parts.property⟩, parts.val.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let f : BoundedWord limit ≃ {p : Σ len : Nat, Fin len → Bool // p.1 ≤ limit} :=
    List.equivSigmaTuple.subtypeEquiv (fun _ => Iff.rfl)
  exact e.trans f.symm

instance (limit : Nat) : Fintype (BoundedWord limit) := Fintype.ofEquiv _ (boundedWordEquiv limit)

def padCoinPrefix {k cap : Nat} (h : k ≤ cap) (tape : Fin cap → Bool) : Fin k → Bool :=
  fun i => tape (i.castLE h)

/-- A length-bounded checker uses the original bits as its actual query.
If a forbidden query is encountered, it rejects instead of consulting
the candidate outside the finite address set. -/
def guardQueryWords (limit : Nat) : OracleDecision (List Bool) Bool → OracleDecision (BoundedWord limit) Bool
  | .result bit => .result bit
  | .ask word next =>
    if h : word.length ≤ limit then .ask ⟨word, h⟩ (fun b => guardQueryWords limit (next b)) else .result false

def extendBoundedWordAnswer {limit : Nat} (candidate : BoundedWord limit → Bool) (word : List Bool) : Bool :=
  if h : word.length ≤ limit then candidate ⟨word, h⟩ else false

abbrev ParityAdviceAddress (length : Nat) := BoundedWord (wordParityQueryLengthBound length)

abbrev ParityAdviceTape (length : Nat) := Fin (wordParityCoinCountBound length) → Bool

def rawParityFixedTapeCount (length adviceBits : Nat) : Nat :=
  adviceBits + wordParityQueryLengthBound length + 2

def boundedParityDecision (length : Nat) (target : ParityAdviceAddress length)
    (tape : ParityAdviceTape length) : OracleDecision (ParityAdviceAddress length) Bool :=
  if h : wordParityCoinCount target.val ≤ wordParityCoinCountBound length then
    if target.val.length ≤ length then
      guardQueryWords (wordParityQueryLengthBound length) (checkPackedWordParityDecision target.val (padCoinPrefix h tape))
    else .result false
  else .result false

end NPOracle.BinaryResidue
