import Theoretical.Witness.OracleDiagonalModel

namespace NPOracle

namespace OracleDiagonal

/-- A query to the base oracle or to a nondeterministic verifier whose
accepting branches record the expected answers to base-oracle tests. -/
inductive LayerQuery where
  | member (word : Word)
  | nondet (branches : List (Word × Bool) → Prop) (budget clock : Nat)
      (bounded : ∀ br, branches br → br.length ≤ budget)
      (localTests : ∀ br, branches br → ∀ test ∈ br, test.1.length ≤ clock)

namespace LayerQuery

def truth (O : Oracle) : LayerQuery → Prop
  | .member w => O w = true
  | .nondet branches _ _ _ _ => ∃ br, branches br ∧ ∀ test ∈ br, O test.1 = test.2

noncomputable def answer (O : Oracle) (Q : LayerQuery) : Bool :=
  @decide (Q.truth O) (Classical.propDecidable _)

def budget : LayerQuery → Nat
  | .member _ => 1
  | .nondet _ cost _ _ _ => cost

def clock : LayerQuery → Nat
  | .member w => w.length
  | .nondet _ _ length _ _ => length

end LayerQuery

abbrev LayerAddress (q : Nat) := Address (2 ^ q - 1) (2 ^ (4 * q))

def encodeLayerAddress (q : Nat) (addr : LayerAddress q) : Word :=
  address q (binaryTranscript q addr.1.val) (binaryTranscript (4 * q) addr.2.val)

end OracleDiagonal

end NPOracle
