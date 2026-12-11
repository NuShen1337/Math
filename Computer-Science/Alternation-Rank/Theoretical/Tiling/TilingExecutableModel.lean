import Theoretical.Tiling.TilingModel
import Paper.Activation
import Theoretical.Machines.Core.VerifierModel
import Mathlib.Logic.Equiv.Fin.Basic

namespace NPOracle.GridTiling

variable {w d : Nat}

def featureGuardBit (i : Check d) (j : Feature w) : Bool :=
  match i, j with
  | _, .inl _ => true
  | .inl _, .inr _ => false
  | .inr (m, _), .inr (m', _) => decide (m = m')

def clockGuardBit (i : Check d) (j : Fin (w + w + 1)) : Bool :=
  match i with
  | .inl _ => decide (j.val < w + w)
  | .inr _ => false

local notation "clockWidth" => w + w + 1
local notation "featuresWidth" => Fintype.card (Feature w)
local notation "repliesWidth" => Fintype.card (Check d)

def featureEdges (layout : Layout w d) (i : Fin (queryCount w d)) (j : Fin i.val) : Bool :=
  (List.finRange repliesWidth).any fun r =>
    (List.finRange featuresWidth).any fun f =>
      (i == ClockedLayout.replySlot clockWidth featuresWidth r) &&
      (j.val == (ClockedLayout.featureSlot clockWidth repliesWidth f).val) &&
      featureGuardBit (layout.check.symm r) (layout.feature.symm f)

def clockEdges (layout : Layout w d) (i : Fin (queryCount w d)) (j : Fin i.val) : Bool :=
  (List.finRange repliesWidth).any fun r =>
    (List.finRange clockWidth).any fun b =>
      (i == ClockedLayout.replySlot clockWidth featuresWidth r) &&
      (j.val == (ClockedLayout.clockSlot repliesWidth featuresWidth b).val) &&
      clockGuardBit (layout.check.symm r) b

/-- The signed edge table can be generated from the field widths and layout alone. -/
def compileSigns (layout : Layout w d) : CertificateVerifier.Signs (queryCount w d) where
  positive i j := featureEdges layout i j || clockEdges layout i j
  negative i j :=
    (decide (j.val < clockWidth ∧ i.val < clockWidth + featuresWidth) || featureEdges layout i j) ||
      clockEdges layout i j

def putAxis (vertical : Bool) (c : Cell w) (value : Fin (2 ^ w)) : Cell w :=
  if vertical then (value, c.2) else (c.1, value)

private theorem axis_in_grid (v : Bool) (c : Cell w) (side : Nat)
    (h : c.1.val < side ∧ c.2.val < side) : axisCoordinate v c < side := by
  cases v
  · exact h.2
  · exact h.1

/-- A matching key only needs the two possible neighbors on its own axis.
The parity selects which of those neighbors to check. -/
def incidentAt (T : Instance w d) (m : Matching) (c : Cell w) : Option (Cell w × Cell w) :=
  if h : c.1.val < T.side ∧ c.2.val < T.side then
    let j := axisCoordinate m.1 c
    if (j % 2 == 1) = m.2 then
      if hi : j + 1 < T.side then
        some (c, putAxis m.1 c ⟨j + 1, Nat.lt_of_lt_of_le hi T.fits⟩)
      else none
    else if hp : 0 < j then
      have hj : j < T.side := axis_in_grid m.1 c T.side h
      some (putAxis m.1 c ⟨j - 1, Nat.lt_of_lt_of_le (by omega) T.fits⟩, c)
    else none
  else none

def matchingKeyAt (T : Instance w d) (m : Matching) (c : Cell w) : Bool × Cell w :=
  match incidentAt T m c with
  | none => (false, c)
  | some edge => (true, edge.1)

/-- Decode the row and column in the clock. The last clock bit is the phase. -/
def clockCell (u : Transcript (w + w + 1)) : Cell w :=
  let a := binaryValue (Fin.init u)
  have h : a < 2 ^ w * 2 ^ w := by
    rw [← Nat.pow_add]
    exact binary_bound _
  finProdFinEquiv.symm ⟨a, h⟩

def featureBitsAt (T : Instance w d) (c : Cell w) (i : Feature w) : Bool :=
  match i with
  | .inl _ => true
  | .inr (m, .inl _) => (matchingKeyAt T m c).1
  | .inr (m, .inr bit) => addressBits (matchingKeyAt T m c).2 bit

def checkBitsAt (T : Instance w d) (s : Selection w d) (i : Check d) : Bool :=
  match i with
  | .inl a => s.tile == a
  | .inr (m, a, b) =>
    if permitted T m.1 a b then false else
      match incidentAt T m s.cell with
      | none => false
      | some e => if s.cell = e.1 then (s.tile == a) else !(s.tile == b)

def legalAt (T : Instance w d) (s : Selection w d) : Bool :=
  decide (s.cell.1.val < T.side ∧ s.cell.2.val < T.side) &&
    decide (((s.cell.1.val = 0 ∨ s.cell.1.val + 1 = T.side) ∧
      (s.cell.2.val = 0 ∨ s.cell.2.val + 1 = T.side)) → s.tile = T.cornerTile)

def realRecordAt (T : Instance w d) (feature : Fin (Fintype.card (Feature w)) → Feature w)
    (check : Fin (Fintype.card (Check d)) → Check d) (s : Selection w d) : RecordBits w d :=
  ClockedLayout.assemble (clockBits s.cell false)
    (fun i => featureBitsAt T s.cell (feature i)) (fun i => checkBitsAt T s (check i))

/-- Read one cell and test its possible tile labels. The two layout maps decode
the slots, so the evaluator does not enumerate the grid to find a record. -/
def outputAt (T : Instance w d) (feature : Fin (Fintype.card (Feature w)) → Feature w)
    (check : Fin (Fintype.card (Check d)) → Check d) (v : RecordBits w d) : Bool :=
  let c := clockCell (ClockedLayout.clock v)
  (List.finRange d).any fun tile =>
    let s : Selection w d := ⟨c, tile⟩
    legalAt T s && (List.finRange (queryCount w d)).all fun i =>
      v i == realRecordAt T feature check s i

def compiledOutput (T : Instance w d) : RecordBits w d → Bool :=
  outputAt T (standardLayout w d).feature.symm (standardLayout w d).check.symm

end NPOracle.GridTiling
