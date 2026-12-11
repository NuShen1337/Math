import Theoretical.Hierarchy.Field.ResidueInterpolationTMModel
import Theoretical.Machines.Circuits.BooleanCircuitModel

namespace NPOracle.LayeredBooleanCircuit

def gateIndex {ticks width : Nat} (time : Fin (ticks + 1)) (slot : Fin width) : Fin ((ticks + 1) * width) :=
  finProdFinEquiv (time, slot)

def previousWire {inputWidth ticks width : Nat} (time : Fin ticks) (out previous : Fin width) :
    Fin (inputWidth + (gateIndex time.succ out).val) :=
  ⟨inputWidth + (gateIndex time.castSucc previous).val, by
    simp only [gateIndex, finProdFinEquiv_apply_val, Fin.val_castSucc, Fin.val_succ, Nat.mul_add, Nat.mul_one]
    omega⟩

def formulaAt {inputWidth width ticks : Nat} (initial : Fin width → UnboundedFormula (Fin inputWidth))
    (update : Fin width → UnboundedFormula (Fin width)) (slot : Fin width) :
    (time : Fin (ticks + 1)) → UnboundedFormula (Fin (inputWidth + (gateIndex time slot).val)) :=
  Fin.cases ((initial slot).renameInputs fun i => i.castLE (Nat.le_add_right _ _))
    (fun t => (update slot).renameInputs (previousWire (inputWidth := inputWidth) t slot))

/-- One gate block per clock tick, plus a block for initialization.
Every reference from an update block points into the preceding block. -/
def circuit {inputWidth width : Nat} (ticks : Nat) (initial : Fin width → UnboundedFormula (Fin inputWidth))
    (update : Fin width → UnboundedFormula (Fin width)) (output : Fin width) : BooleanCircuit inputWidth where
  gateCount := (ticks + 1) * width
  gate g :=
    let pair : Fin (ticks + 1) × Fin width := finProdFinEquiv.symm g
    cast (congrArg (fun slot : Fin ((ticks + 1) * width) => UnboundedFormula (Fin (inputWidth + slot.val)))
      (finProdFinEquiv.apply_symm_apply g)) (formulaAt initial update pair.2 pair.1)
  output := (gateIndex (Fin.last ticks) output).natAdd inputWidth

def evaluateLayers {inputWidth width : Nat} (initial : Fin width → UnboundedFormula (Fin inputWidth))
    (update : Fin width → UnboundedFormula (Fin width)) (input : Transcript inputWidth) : Nat → Fin width → Bool
  | 0 => fun i => (initial i).eval input
  | t + 1 => fun i => (update i).eval (evaluateLayers initial update input t)

end NPOracle.LayeredBooleanCircuit
