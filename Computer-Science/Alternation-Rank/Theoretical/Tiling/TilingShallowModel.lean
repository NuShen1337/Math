import Theoretical.Tiling.TilingCircuitModel
import Theoretical.Machines.Circuits.UnboundedFormulaModel

namespace NPOracle.GridTiling.Shallow

open UnboundedFormula

variable {w d : Nat}

abbrev RecordFormula (w d : Nat) := UnboundedFormula (Fin (queryCount w d))

def clockInput (i : Fin (w + w + 1)) : RecordFormula w d := .input (clockWire i)

def rowInput (i : Fin w) : RecordFormula w d := clockInput (i.castAdd w).castSucc

def columnInput (i : Fin w) : RecordFormula w d := clockInput (i.natAdd w).castSucc

def axisInput (vertical : Bool) (i : Fin w) : RecordFormula w d :=
  if vertical then rowInput i else columnInput i

def lowBit {α : Type} : {n : Nat} → (Fin n → UnboundedFormula α) → UnboundedFormula α
  | 0, _ => .literal false
  | n + 1, bits => bits (Fin.last n)

def borderFormula (coordinate : Fin w → RecordFormula w d) (side : Nat) : RecordFormula w d :=
  either (wordLt coordinate 1) (.neg (wordLt coordinate (side - 1)))

def insideFormula (T : Instance w d) : RecordFormula w d :=
  both (wordLt rowInput T.side) (wordLt columnInput T.side)

def legalFormula (T : Instance w d) (tile : Fin d) : RecordFormula w d :=
  both (insideFormula T)
    (either (.neg (both (borderFormula rowInput T.side) (borderFormula columnInput T.side)))
      (.literal (tile == T.cornerTile)))

def parityFormula (m : Matching) : RecordFormula w d :=
  agree (lowBit (axisInput m.1)) (.literal m.2)

def incomingFormula (T : Instance w d) (m : Matching) : RecordFormula w d :=
  both (insideFormula T) (both (.neg (parityFormula m)) (.neg (wordLt (axisInput m.1) 1)))

def outgoingFormula (T : Instance w d) (m : Matching) : RecordFormula w d :=
  both (insideFormula T) (both (parityFormula m) (wordLt (axisInput m.1) (T.side - 1)))

def keyAddressFormula (T : Instance w d) (m : Matching) : Fin (w + w) → RecordFormula w d :=
  let fromEarlier := incomingFormula T m
  if m.1 then
    Fin.append (fun i => select fromEarlier (wordPred rowInput i) (rowInput i)) columnInput
  else Fin.append rowInput (fun i => select fromEarlier (wordPred columnInput i) (columnInput i))

def featureFormula (T : Instance w d) (f : Feature w) : RecordFormula w d :=
  match f with
  | .inl _ => .literal true
  | .inr (m, .inl _) => either (incomingFormula T m) (outgoingFormula T m)
  | .inr (m, .inr bit) => keyAddressFormula T m bit

def checkFormula (T : Instance w d) (tile : Fin d) (f : Check d) : RecordFormula w d :=
  match f with
  | .inl a => .literal (tile == a)
  | .inr (m, a, b) =>
    if permitted T m.1 a b then .literal false else
      either (both (outgoingFormula T m) (.literal (tile == a)))
        (both (incomingFormula T m) (.literal (!(tile == b))))

def featureAgreement (T : Instance w d) (i : Fin (Fintype.card (Feature w))) : RecordFormula w d :=
  let f := (standardLayout w d).feature.symm i
  agree (.input (featureWire f)) (featureFormula T f)

def checkAgreement (T : Instance w d) (tile : Fin d) (i : Fin (Fintype.card (Check d))) : RecordFormula w d :=
  let f := (standardLayout w d).check.symm i
  agree (.input (checkWire f)) (checkFormula T tile f)

def recordFormula (T : Instance w d) (tile : Fin d) : RecordFormula w d :=
  both (.neg (clockInput (Fin.last (w + w))))
    (both (.all (featureAgreement T)) (.all (checkAgreement T tile)))

/-- The final OR ranges over tile labels, and each record is checked by one
AND over all its feature fields and one AND over all its check fields. -/
def outputFormula (T : Instance w d) : RecordFormula w d :=
  .any fun tile : Fin d => both (legalFormula T tile) (recordFormula T tile)

def comparisonSizeBound (w : Nat) : Nat := 1 + w * (4 + 2 * w)

def fieldSizeBound (w : Nat) : Nat := 48 + 4 * w + 6 * comparisonSizeBound w

def outputSizeBound (w d : Nat) : Nat :=
  1 + d * (17 + 6 * comparisonSizeBound w + queryCount w d * (7 + 2 * fieldSizeBound w))

end NPOracle.GridTiling.Shallow
