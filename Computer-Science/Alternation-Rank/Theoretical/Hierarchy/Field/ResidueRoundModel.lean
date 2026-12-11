import Theoretical.Hierarchy.Field.BinaryResidueCheckerModel

namespace NPOracle.BinaryResidue.Rounds

open LocalArithmetization

variable {h r : Nat}

/-- A message determines the claimed sum at the start of a round
and the claim to carry forward after the challenge. -/
structure Edge (h : Nat) where
  incoming : Coefficients h
  outgoing : Coefficients h

def advance (state : Bool × Coefficients h) (e : Edge h) : Bool × Coefficients h :=
  (state.1 && equalCodes e.incoming state.2, e.outgoing)

def check (edges : List (Edge h)) (claim last : Coefficients h) : Bool :=
  let state := edges.foldl advance (true,claim)
  state.1 && equalCodes state.2 last

def edge {d : Nat} (modulus : Coefficients h) (nodes values : Fin (d+1) → Coefficients h)
    (point : Coefficients h) : Edge h :=
  let eval := interpolateValue modulus nodes values
  ⟨add (eval (fun _ => 0)) (eval (oneCoeffs h)),eval point⟩

def edges {d : Nat} (modulus : Coefficients h) (nodes : Fin (d+1) → Coefficients h)
    (tape : Fin r → Coefficients h) (samples : Fin r → Fin (d+1) → Coefficients h) :=
  List.ofFn fun i => edge modulus nodes (samples i) (tape i)

def past (history : List (Coefficients h)) (tape : Fin r → Coefficients h) (i : Fin r) :=
  history ++ (List.ofFn tape).take i.val

def messages {d : Nat} (provide : List (Coefficients h) → Nat → Fin (d+1) → Coefficients h)
    (history : List (Coefficients h)) (tape : Fin r → Coefficients h) :
    Fin r → Fin (d+1) → Coefficients h :=
  fun i => provide (past history tape i) (r - (i.val+1))

/-- A one-batch version of the arithmetic test, given all sample vectors.
Neither query selection nor array dimensions depend on the replies. -/
def verify (modulus : Coefficients h) (cs : List Constraint) (nodes : Fin (degreeBound cs+1) → Coefficients h)
    (history : List (Coefficients h)) (tape : Fin r → Coefficients h)
    (samples : Fin r → Fin (degreeBound cs+1) → Coefficients h) (claim : Coefficients h) : Bool :=
  check (edges modulus nodes tape samples) claim (traceCode modulus cs (history ++ List.ofFn tape))

end NPOracle.BinaryResidue.Rounds
