import Theoretical.Tiling.TilingInputModel
import Theoretical.Machines.Circuits.FormulaWireBlockTMModel

namespace NPOracle.GridTiling.TilingFormulaEncoding

open ThresholdEncoding FormulaWireBlockTM

def literal (b : Bool) : List Bool := [false, false, b]
def wire (i : Nat) : List Bool := atomBits i (some true)
def neg (p : List Bool) : List Bool := [false, true, true] ++ p

def all {n : Nat} (child : Fin n → List Bool) : List Bool :=
  [true, false, false] ++ unary n ++ (List.finRange n).flatMap child

def any {n : Nat} (child : Fin n → List Bool) : List Bool :=
  [true, false, true] ++ unary n ++ (List.finRange n).flatMap child

def both (p q : List Bool) : List Bool := all (Fin.cons p (fun _ : Fin 1 => q))
def either (p q : List Bool) : List Bool := any (Fin.cons p (fun _ : Fin 1 => q))
def agree (p q : List Bool) : List Bool := either (both p q) (both (neg p) (neg q))
def xor (p q : List Bool) : List Bool := either (both (neg p) q) (both p (neg q))
def select (p y n : List Bool) : List Bool := either (both p y) (both (neg p) n)

def term (base : Nat) {n : Nat} (bits : Fin n → Bool) (pivot : Fin n) : List Bool :=
  if bits pivot then
    both (neg (wire (base + pivot.val))) (formulaBits base (prefixMask bits pivot))
  else literal false

def comparison (base width bound : Nat) : List Bool :=
  if 2 ^ width ≤ bound then literal true else any (term base (binaryTranscript width bound))

def predecessor (base : Nat) {n : Nat} (pos : Fin n) : List Bool :=
  xor (wire (base + pos.val)) (formulaBits base (borrowMask pos))

def axisBase (w : Nat) (vertical : Bool) : Nat := if vertical then 0 else w

variable {w d : Nat}

def inside (T : Instance w d) : List Bool :=
  both (comparison 0 w T.side) (comparison w w T.side)

def border (base width side : Nat) : List Bool :=
  either (comparison base width 1) (neg (comparison base width (side - 1)))

def legal (T : Instance w d) (tile : Fin d) : List Bool :=
  both (inside T)
    (either (neg (both (border 0 w T.side) (border w w T.side))) (literal (tile == T.cornerTile)))

def lowWire (base width : Nat) : List Bool :=
  match width with
  | 0 => literal false
  | w + 1 => wire (base + w)

def parity (w : Nat) (m : Matching) : List Bool := agree (lowWire (axisBase w m.1) w) (literal m.2)

def incoming (T : Instance w d) (m : Matching) : List Bool :=
  both (inside T) (both (neg (parity w m)) (neg (comparison (axisBase w m.1) w 1)))

def outgoing (T : Instance w d) (m : Matching) : List Bool :=
  both (inside T) (both (parity w m) (comparison (axisBase w m.1) w (T.side - 1)))

def keyAddress (T : Instance w d) (m : Matching) : Fin (w + w) → List Bool :=
  let previous := incoming T m
  let row (i : Fin w) := wire i.val
  let column (i : Fin w) := wire (w + i.val)
  if m.1 then
    Fin.append (fun i => select previous (predecessor 0 i) (row i)) column
  else
    Fin.append row (fun i => select previous (predecessor w i) (column i))

def feature (T : Instance w d) : Feature w → List Bool
  | .inl _ => literal true
  | .inr (m, .inl _) => either (incoming T m) (outgoing T m)
  | .inr (m, .inr bit) => keyAddress T m bit

def check (T : Instance w d) (tile : Fin d) : Check d → List Bool
  | .inl a => literal (tile == a)
  | .inr (m, a, b) =>
    if permitted T m.1 a b then literal false
    else either (both (outgoing T m) (literal (tile == a))) (both (incoming T m) (literal (!(tile == b))))

def featureTests (T : Instance w d) (slot : Fin (Fintype.card (Feature w))) : List Bool :=
  agree (wire ((w + w + 1) + slot.val)) (feature T ((standardLayout w d).feature.symm slot))

def checkTests (T : Instance w d) (tile : Fin d) (slot : Fin (Fintype.card (Check d))) : List Bool :=
  agree (wire ((w + w + 1) + (Fintype.card (Feature w) + slot.val)))
    (check T tile ((standardLayout w d).check.symm slot))

def record (T : Instance w d) (tile : Fin d) : List Bool :=
  both (neg (wire (w + w))) (both (all (featureTests T)) (all (checkTests T tile)))

def formula (T : Instance w d) : List Bool := any fun tile : Fin d => both (legal T tile) (record T tile)

def circuit (T : Instance w d) : List Bool := unary 1 ++ unary (queryCount w d) ++ formula T

end NPOracle.GridTiling.TilingFormulaEncoding
