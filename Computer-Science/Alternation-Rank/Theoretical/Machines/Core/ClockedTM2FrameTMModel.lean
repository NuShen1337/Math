import Theoretical.Machines.Core.UnaryHornerTMModel
import Theoretical.Machines.Core.ClockedTM2TilingModel

namespace NPOracle.ClockedTM2Budget.FrameTM

open Turing

inductive Front where
  | raw | stored | exponent | output
  deriving DecidableEq

instance : Fintype Front := Fintype.ofList [.raw, .stored, .exponent, .output] (by intro k; cases k <;> simp)

abbrev Slot := Front ⊕ UnaryHornerTM.Slot
abbrev Alphabet := fun _ : Slot => Bool
abbrev Register := Bool × Bool

inductive Label (n : Nat) where
  | seed | read | eval (child : UnaryHornerTM.Label n)
  | padding | data | width | exponent
  deriving DecidableEq, Fintype

abbrev Code (n : Nat) := TM2.Stmt Alphabet (Label n) Register
abbrev Cfg (n : Nat) := TM2.Cfg Alphabet (Label n) Register

def polyPhase (n : Nat) : StackPhaseLink.Phase UnaryHornerTM.Alphabet (UnaryHornerTM.Label n) Bool Alphabet (Label n) Register where
  slot := .inr
  alphabet _ := rfl
  load := Prod.snd
  save b := (false, b)
  label := .eval
  stop := .padding

def jump {n : Nat} (l : Label n) : Code n := .load (fun _ => (false, false)) (.goto fun _ => l)

def pop {n : Nat} (k : Slot) (yes no : Code n) : Code n :=
  .pop k (fun _ v => (v.isSome, v.getD false)) (.branch Prod.fst yes no)

def zeros {n : Nat} : Nat → Code n → Code n
  | 0, next => next
  | k + 1, next => .push (.inl .output) (fun _ => false) (zeros k next)

def instructions (coefficients : List Nat) (depth : Nat) : Label coefficients.length → Code coefficients.length
  | .seed => zeros (4 * (depth + 10)) (jump .read)
  | .read => pop (.inl .raw)
      (.push (.inl .stored) Prod.snd (.push (.inr (.inl false)) (fun _ => true) (zeros 4 (jump .read))))
      (jump (.eval (.enter 0 false)))
  | .eval child => StackPhaseLink.code (polyPhase coefficients.length) (UnaryHornerTM.instructions coefficients child)
  | .padding => pop (.inr (.inr (UnaryHornerTM.finalSlot coefficients.length false)))
      (.push (.inl .exponent) (fun _ => true) (zeros 4 (jump .padding))) (jump .data)
  | .data => pop (.inl .stored) (.push (.inl .output) Prod.snd (jump .data))
      (.push (.inl .output) (fun _ => false) (jump .width))
  | .width => pop (.inr (.inl false)) (.push (.inl .output) (fun _ => true) (jump .width))
      (.push (.inl .output) (fun _ => false) (jump .exponent))
  | .exponent => pop (.inl .exponent) (.push (.inl .output) (fun _ => true) (jump .exponent))
      (.load (fun _ => (false, false)) .halt)

abbrev machine (coefficients : List Nat) (depth : Nat) : FinTM2 where
  K := Slot
  k₀ := .inl .raw
  k₁ := .inl .output
  Γ := Alphabet
  Λ := Label coefficients.length
  main := .seed
  σ := Register
  initialState := (false, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions coefficients depth

structure Tapes where
  raw : List Bool := []
  stored : List Bool := []
  exponent : Nat := 0
  output : List Bool := []
  width : Nat := 0
  left : Nat := 0
  right : Nat := 0

def slots (t : Tapes) : Slot → List Bool
  | .inl .raw => t.raw
  | .inl .stored => t.stored
  | .inl .exponent => UnaryProductTM.cells t.exponent
  | .inl .output => t.output
  | .inr (.inl false) => UnaryProductTM.cells t.width
  | .inr (.inl true) => []
  | .inr (.inr false) => UnaryProductTM.cells t.left
  | .inr (.inr true) => UnaryProductTM.cells t.right

def cfg {n : Nat} (label : Option (Label n)) (t : Tapes) : Cfg n := ⟨label, (false, false), slots t⟩

def active (t : Tapes) (key : Bool) : Nat := if key then t.right else t.left

def setActive (t : Tapes) (key : Bool) (a : Nat) : Tapes :=
  if key then { t with right := a } else { t with left := a }

open Polynomial in
noncomputable def time (p : Polynomial Nat) : Polynomial Nat :=
  UnaryHornerTM.clockPolynomial (UnaryHornerTM.coefficientsOf p) 0 + C 3 * X + C 2 * p + C 6

end NPOracle.ClockedTM2Budget.FrameTM
