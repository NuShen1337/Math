namespace NPOracle.BinaryWord

def littleValue : List Bool → Nat
  | [] => 0
  | b :: tail => 2 * littleValue tail + if b then 1 else 0

def sumBit (a b carry : Bool) : Bool := Bool.xor (Bool.xor a b) carry

def carryBit (a b carry : Bool) : Bool := (a && b) || ((a || b) && carry)

def addDigits : Nat → Bool → List Bool → List Bool → List Bool
  | 0, carry, _, _ => if carry then [true] else []
  | n + 1, carry, a, b =>
    let x := a.headD false
    let y := b.headD false
    sumBit x y carry :: addDigits n (carryBit x y carry) a.tail b.tail

def add (a b : List Bool) : List Bool := addDigits (max a.length b.length) false a b

def accumulate (factor acc : List Bool) : List Bool → List Bool
  | [] => acc
  | b :: rest => accumulate (false :: factor) (if b then add factor acc else acc) rest

def trim : List Bool → List Bool
  | false :: rest => trim rest
  | bits => bits

/-- A predecessor in the same width, except that zero has no predecessor. -/
def decrement : List Bool → Option (List Bool)
  | [] => none
  | true :: rest => some (false :: rest)
  | false :: rest => (decrement rest).map (true :: ·)

end NPOracle.BinaryWord
