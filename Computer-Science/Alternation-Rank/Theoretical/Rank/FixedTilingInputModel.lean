import Theoretical.Tiling.TilingInputModel
import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.GridTiling.FixedTilingInput

open ThresholdEncoding Turing

/-- The tile rules and corner are fixed. Only the side length comes from
the input word. -/
def header (rules : TilingInput) : List Bool :=
  unary rules.tiles ++ unary rules.corner.val ++ encodeTable rules.horizontal ++ encodeTable rules.vertical

def wrap (rules : TilingInput) (bits : List Bool) : List Bool :=
  if bits.any id then header rules ++ bits else []

inductive Stack where
  | input | reversed | output
  deriving DecidableEq

instance : Fintype Stack :=
  Fintype.ofList [.input, .reversed, .output] (by intro k; cases k <;> simp)

inductive Label where
  | scan | restore
  deriving DecidableEq

instance : Fintype Label :=
  Fintype.ofList [.scan, .restore] (by intro l; cases l <;> simp)

abbrev Alphabet (_ : Stack) := Bool
abbrev Register := Option Bool × Bool
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def emit : List Bool → Code
  | [] => .halt
  | b :: tail => .push .output (fun _ => b) (emit tail)

def jump (l : Label) (keepSeen : Bool := false) : Code :=
  .load (fun r => (none, keepSeen && r.2)) (.goto fun _ => l)

def instructions (rules : TilingInput) : Label → Code
  | .scan =>
    .pop .input (fun r b => (b, r.2 || b.getD false))
      (.branch (fun r => r.1.isSome)
        (.push .reversed (fun r => r.1.getD false) (jump .scan true))
        (.branch Prod.snd (jump .restore) .halt))
  | .restore =>
    .pop .reversed (fun _ b => (b, false))
      (.branch (fun r => r.1.isSome)
        (.push .output (fun r => r.1.getD false) (jump .restore))
        (emit (header rules).reverse))

def machine (rules : TilingInput) : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .scan
  σ := Register
  initialState := (none, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions rules

end NPOracle.GridTiling.FixedTilingInput
