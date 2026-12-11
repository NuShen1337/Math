import Theoretical.Machines.Core.UnaryProductTMModel
import Theoretical.Machines.Core.StackPhaseLink
import Mathlib.Algebra.Polynomial.Inductions

namespace NPOracle.UnaryHornerTM

open Turing

abbrev Slot := Bool ⊕ Bool
abbrev Alphabet := fun _ : Slot => Bool

inductive Label (n : Nat) where
  | enter (i : Fin (n + 1)) (active : Bool)
  | product (i : Fin n) (active : Bool) (child : UnaryProductTM.Label)
  | commit (i : Fin n) (active : Bool)
  deriving DecidableEq, Fintype

abbrev Code (n : Nat) := TM2.Stmt Alphabet (Label n) Bool
abbrev Cfg (n : Nat) := TM2.Cfg Alphabet (Label n) Bool

def phase {n : Nat} (i : Fin n) (active : Bool) :
    StackPhaseLink.Phase UnaryProductTM.Alphabet UnaryProductTM.Label Bool Alphabet (Label n) Bool where
  slot := fun | .count => .inr active | .base => .inl false | .scratch => .inl true | .output => .inr (!active)
  alphabet _ := rfl
  load := id
  save := id
  label := .product i active
  stop := .commit i active

def pushCells {n : Nat} (slot : Slot) : Nat → Code n → Code n
  | 0, tail => tail
  | k + 1, tail => .push slot (fun _ => true) (pushCells slot k tail)

/-- Process the coefficients from most significant to least significant.
Each multiplication consumes the old accumulator and writes into the
other stack. The following finite instruction prepends the fixed coefficient. -/
def instructions (coefficients : List Nat) : Label coefficients.length → Code coefficients.length
  | .enter i active => if h : i.val < coefficients.length then .goto fun _ => .product ⟨i.val, h⟩ active .next else .halt
  | .product i active label => StackPhaseLink.code (phase i active) (UnaryProductTM.instructions label)
  | .commit i active => pushCells (.inr (!active)) coefficients[i]
      (.goto fun _ => .enter i.succ (!active))

def finalSlot : Nat → Bool → Bool
  | 0, active => active
  | length + 1, active => finalSlot length (!active)

def machine (coefficients : List Nat) : FinTM2 where
  K := Slot
  k₀ := .inl false
  k₁ := .inr (finalSlot coefficients.length false)
  Γ := Alphabet
  Λ := Label coefficients.length
  main := .enter 0 false
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions coefficients

def config {n : Nat} (label : Option (Label n)) (active : Bool) (base value other : Nat) : Cfg n :=
  ⟨label, false, fun
    | .inl false => UnaryProductTM.cells base
    | .inl true => []
    | .inr slot => UnaryProductTM.cells (if slot = active then value else other)⟩

def evaluate (coefficients : List Nat) (base initial : Nat) : Nat :=
  coefficients.foldl (fun value coefficient => value * base + coefficient) initial

def clock (base : Nat) : List Nat → Nat → Nat
  | [], _ => 1
  | coefficient :: rest, value => value * (2 * base + 3) + 3 + clock base rest (value * base + coefficient)

open Polynomial in
noncomputable def clockPolynomial : List Nat → Polynomial Nat → Polynomial Nat
  | [], _ => C 1
  | coefficient :: rest, value => value * (C 2 * X + C 3) + C 3 + clockPolynomial rest (value * X + C coefficient)

open Polynomial in
noncomputable def coefficientsUpTo : Nat → Polynomial Nat → List Nat
  | 0, _ => []
  | length + 1, p => coefficientsUpTo length p.divX ++ [p.coeff 0]

noncomputable def coefficientsOf (p : Polynomial Nat) : List Nat := coefficientsUpTo (p.natDegree + 1) p

end NPOracle.UnaryHornerTM
