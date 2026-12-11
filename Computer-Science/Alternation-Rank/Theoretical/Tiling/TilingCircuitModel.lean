import Theoretical.Machines.Circuits.BinaryFormulaModel
import Theoretical.Tiling.TilingVerifierModel

namespace NPOracle.GridTiling

open BoolFormula

variable {w d : Nat}

abbrev RecordFormula (w d : Nat) := BoolFormula (Fin (queryCount w d))

def clockWire (i : Fin (w + w + 1)) : Fin (queryCount w d) :=
  ClockedLayout.clockSlot (Fintype.card (Check d)) (Fintype.card (Feature w)) i

def clockInput (i : Fin (w + w + 1)) : RecordFormula w d := .input (clockWire i)

def rowInput (i : Fin w) : RecordFormula w d := clockInput (i.castAdd w).castSucc

def columnInput (i : Fin w) : RecordFormula w d := clockInput (i.natAdd w).castSucc

def featureWire (field : Feature w) : Fin (queryCount w d) :=
  ClockedLayout.featureSlot (w + w + 1) (Fintype.card (Check d)) ((standardLayout w d).feature field)

def featureInput (field : Feature w) : RecordFormula w d := .input (featureWire field)

def checkWire (field : Check d) : Fin (queryCount w d) :=
  ClockedLayout.replySlot (w + w + 1) (Fintype.card (Feature w)) ((standardLayout w d).check field)

def checkInput (field : Check d) : RecordFormula w d := .input (checkWire field)

def axisInput (vertical : Bool) (i : Fin w) : RecordFormula w d :=
  if vertical then rowInput i else columnInput i

def lowBitFormula {α : Type} : {w : Nat} → (Fin w → BoolFormula α) → BoolFormula α
  | 0, _ => .literal false
  | n + 1, bits => bits (Fin.last n)

def borderFormula (coordinate : Fin w → RecordFormula w d) (side : Nat) : RecordFormula w d :=
  .disj (wordLt coordinate 1) (.neg (wordLt coordinate (side - 1)))

def insideFormula (T : Instance w d) : RecordFormula w d :=
  .conj (wordLt rowInput T.side) (wordLt columnInput T.side)

/-- Filter cells outside the square and enforce the prescribed corner tile. -/
def legalFormula (T : Instance w d) (tile : Fin d) : RecordFormula w d :=
  .conj (insideFormula T)
    (implies (.conj (borderFormula rowInput T.side) (borderFormula columnInput T.side))
      (.literal (tile == T.cornerTile)))

def matchedParityFormula (m : Matching) : RecordFormula w d :=
  agree (lowBitFormula (axisInput m.1)) (.literal m.2)

def incomingFormula (T : Instance w d) (m : Matching) : RecordFormula w d :=
  .conj (insideFormula T)
    (.conj (.neg (matchedParityFormula m)) (.neg (wordLt (axisInput m.1) 1)))

def outgoingFormula (T : Instance w d) (m : Matching) : RecordFormula w d :=
  .conj (insideFormula T) (.conj (matchedParityFormula m) (wordLt (axisInput m.1) (T.side - 1)))

def keyAddressFormula (T : Instance w d) (m : Matching) : Fin (w + w) → RecordFormula w d :=
  let before := incomingFormula T m
  if m.1 then
    Fin.append (fun i => select before (wordPred rowInput i) (rowInput i)) columnInput
  else Fin.append rowInput (fun i => select before (wordPred columnInput i) (columnInput i))

def featureFormula (T : Instance w d) (field : Feature w) : RecordFormula w d :=
  match field with
  | .inl _ => .literal true
  | .inr (m, .inl _) => .disj (incomingFormula T m) (outgoingFormula T m)
  | .inr (m, .inr bit) => keyAddressFormula T m bit

def checkFormula (T : Instance w d) (tile : Fin d) (field : Check d) : RecordFormula w d :=
  match field with
  | .inl a => .literal (tile == a)
  | .inr (m, a, b) =>
    if permitted T m.1 a b then .literal false else
      .disj (.conj (outgoingFormula T m) (.literal (tile == a)))
        (.conj (incomingFormula T m) (.literal (!(tile == b))))

def recordFormula (T : Instance w d) (tile : Fin d) : RecordFormula w d :=
  let layout := standardLayout w d
  .conj (.neg (clockInput (Fin.last (w + w))))
    (.conj
      (all ((List.finRange (Fintype.card (Feature w))).map fun i =>
        let field := layout.feature.symm i
        agree (featureInput field) (featureFormula T field)))
      (all ((List.finRange (Fintype.card (Check d))).map fun i =>
        let field := layout.check.symm i
        agree (checkInput field) (checkFormula T tile field))))

/-- The output is the disjunction over the explicit tile alphabet, with the
cell recovered from the clock by the per-field checks. -/
def outputFormula (T : Instance w d) : RecordFormula w d :=
  any ((List.finRange d).map fun tile => .conj (legalFormula T tile) (recordFormula T tile))

def structuralRankFormula (T : Instance w d) {k : Nat} : RankCircuit.Formula (queryCount w d) k :=
  RankCircuit.verifier (compileSigns (standardLayout w d)) (outputFormula T) (.literal true)

def lastBitLegalFormula (T : Instance w d) : BoolFormula (Fin (queryCount w d + 1)) :=
  implies (.input (Fin.last (queryCount w d))) ((outputFormula T).rename Fin.castSucc)

def lastBitRankFormula (T : Instance w d) {k : Nat} : RankCircuit.Formula (queryCount w d + 1) k :=
  RankCircuit.verifier (FinalOutput.extendSigns (compileSigns (standardLayout w d)))
    (.input (Fin.last (queryCount w d))) (lastBitLegalFormula T)

end NPOracle.GridTiling
