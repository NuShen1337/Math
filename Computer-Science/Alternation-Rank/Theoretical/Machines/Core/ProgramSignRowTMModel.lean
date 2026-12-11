import Theoretical.Rank.RankHeaderTMModel

namespace NPOracle.ProgramSignRowTM

open Turing

inductive Stack where
  | plane (negative : Bool)
  | backward (negative : Bool)
  | row (negative : Bool)
  | counter (arity : Bool)
  | scratch (arity : Bool)
  | history (right : Bool)
  | index
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .counter _ | .scratch _ | .index => Unit
  | _ => Bool

inductive Label where
  | scan (arity : Bool)
  | restorePrefix
  | restorePadding
  deriving DecidableEq, Fintype

structure Register where
  positive : Option Bool := none
  negative : Option Bool := none
  marked : Bool := false
  okay : Bool := false
  deriving Fintype

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => {}) (.goto fun _ => l)

def paired (source : Bool → Stack) (alphabet : ∀ b, Alphabet (source b) = Bool) (body : Code) : Code :=
  .pop (source false) (fun r o => {r with positive := o.map (cast (alphabet false))})
    (.pop (source true) (fun r o => {r with negative := o.map (cast (alphabet true))})
      (.branch (fun r => r.positive.isSome && r.negative.isSome) body (.load (fun _ => {}) .halt)))

def store (target : Bool → Stack) (alphabet : ∀ b, Bool = Alphabet (target b)) (body : Code) : Code :=
  .push (target false) (fun r => cast (alphabet false) (r.positive.getD false))
    (.push (target true) (fun r => cast (alphabet true) (r.negative.getD false)) body)

def seed : Code :=
  .push (.history false) (fun _ => false) (.push (.history true) (fun _ => false)
    (.push .index (fun _ => ()) (jump (.scan true))))

def instructions : Label → Code
  | .scan arity => .pop (.counter arity) (fun _ u => {marked := u.isSome})
      (.branch (·.marked)
        (paired .plane (fun _ => rfl) (.push (.scratch arity) (fun _ => ())
          (if arity then store .backward (fun _ => rfl) seed else jump (.scan false))))
        (jump (if arity then .scan false else .restorePrefix)))
  | .restorePrefix => .pop (.scratch true) (fun _ u => {marked := u.isSome})
      (.branch (·.marked) (paired .backward (fun _ => rfl)
        (store .row (fun _ => rfl) (.push (.counter true) (fun _ => ()) (jump .restorePrefix))))
        (jump .restorePadding))
  | .restorePadding => .pop (.scratch false) (fun _ u => {marked := u.isSome})
      (.branch (·.marked) (.push (.counter false) (fun _ => ()) (jump .restorePadding))
        (.load (fun _ => {okay := true}) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .plane false
  k₁ := .row false
  Γ := Alphabet
  Λ := Label
  main := .scan true
  σ := Register
  initialState := {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  positivePlane : List Bool := []
  negativePlane : List Bool := []
  positiveBackward : List Bool := []
  negativeBackward : List Bool := []
  positiveRow : List Bool := []
  negativeRow : List Bool := []
  arity : List Unit := []
  padding : List Unit := []
  usedPrefix : List Unit := []
  usedPadding : List Unit := []
  left : List Bool := []
  right : List Bool := []
  index : List Unit := []

def bank (t : Tapes) : (k : Stack) → List (Alphabet k)
  | .plane false => t.positivePlane
  | .plane true => t.negativePlane
  | .backward false => t.positiveBackward
  | .backward true => t.negativeBackward
  | .row false => t.positiveRow
  | .row true => t.negativeRow
  | .counter false => t.padding
  | .counter true => t.arity
  | .scratch false => t.usedPadding
  | .scratch true => t.usedPrefix
  | .history false => t.left
  | .history true => t.right
  | .index => t.index

def config (l : Option Label) (r : Register) (t : Tapes) : Cfg := ⟨l,r,bank t⟩
def ready (l : Label) (t : Tapes) : Cfg := config (some l) {} t

def start (arity padding : Nat) (pos neg : List Bool) : Cfg :=
  ready (.scan true) {
    positivePlane := pos
    negativePlane := neg
    arity := List.replicate arity ()
    padding := List.replicate padding () }

def final (arity padding : Nat) (pos neg rowP rowN : List Bool) : Cfg :=
  config none {okay := true} {
    positivePlane := pos
    negativePlane := neg
    positiveRow := rowP
    negativeRow := rowN
    arity := List.replicate arity ()
    padding := List.replicate padding ()
    left := List.replicate arity false
    right := List.replicate arity false
    index := List.replicate arity () }

def timeBound (arity padding : Nat) := 2*(arity+padding)+4

end NPOracle.ProgramSignRowTM
