import Theoretical.Hierarchy.Toda.TodaCountBitsModel
import Theoretical.Hierarchy.Field.ResidueInterpolationTMModel
import Theoretical.Hierarchy.Advice.RawParityCircuitCheckerModel

namespace NPOracle.TodaCountLift

/-- One formula for the recursive verifier. The first three child checks
are shared by the two tag cases, and the fourth is checked or pinned. -/
def expandedFormula {α : Type} {outer leaf : Nat} (verify : UnboundedFormula (Fin (outer + leaf)))
    (outerWires : Fin outer → α) : (t : Nat) → (Fin (reservedBits leaf t) → α) → UnboundedFormula α
  | 0, wires => verify.renameInputs (Fin.addCases outerWires wires)
  | t + 1, wires =>
    let tag (i : Fin 3) := UnboundedFormula.input (wires (finSumFinEquiv (.inl i)))
    let child (i : Fin 4) (j : Fin (reservedBits leaf t)) := wires (finSumFinEquiv (.inr (finProdFinEquiv (i, j))))
    let firstThree := UnboundedFormula.all fun i : Fin 3 => expandedFormula verify outerWires t (child i.castSucc)
    let last := expandedFormula verify outerWires t (child (Fin.last 3))
    let blank := UnboundedFormula.all fun i => .neg (.input (child (Fin.last 3) i))
    .both firstThree (.select (tag 0) (.both (.neg (.both (tag 1) (tag 2))) last) blank)

def countCircuit {outer leaf : Nat} (verify : UnboundedFormula (Fin (outer + leaf))) (levels : Nat) :
    BooleanCircuit (outer + reservedBits leaf levels) :=
  BooleanCircuit.ofFormula (expandedFormula verify (fun i => i.castAdd _) levels (fun i => i.natAdd outer))

def countWord {outer leaf : Nat} (verify : UnboundedFormula (Fin (outer + leaf))) (levels : Nat) : List Bool :=
  BinaryResidue.encodeParityCircuit ⟨_, countCircuit verify levels⟩

noncomputable def exactCount (word : List Bool) : Nat :=
  match BinaryResidue.readParityCircuit word with
  | none => 0
  | some q => eventCount (Transcript q.1) (fun x => q.2.eval x = true)

end NPOracle.TodaCountLift
