import Theoretical.Machines.SAT.SATQueryCertificateModel
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.BitStream

open Turing Polynomial

/-- A finite control can emit or skip a bit at each input position, and
emit at most one last bit when it encounters the end of the input. -/
structure Table where
  State : Type
  finite : Fintype State
  start : State
  read : State → Bool → State × Option Bool
  stop : State → Option Bool

namespace Table

variable (T : Table)

def scan (s : T.State) : List Bool → List Bool
  | [] => (T.stop s).toList
  | b :: w => (T.read s b).2.toList ++ scan (T.read s b).1 w

def apply (rev : Bool) (w : List Bool) :=
  if rev then (T.scan T.start w).reverse else T.scan T.start w

abbrev Reg := T.State × Option Bool
abbrev Code := TM2.Stmt (fun _ : Bool => Bool) Bool T.Reg
abbrev Cfg := TM2.Cfg (fun _ : Bool => Bool) Bool T.Reg

def reset (next : T.Code) : T.Code := .load (fun _ => (T.start, none)) next
def clear (q : Bool) : T.Code := .load (fun r => (r.1, none)) (.goto fun _ => q)

def emit (next : T.Code) : T.Code :=
  .branch (fun r => r.2.isSome) (.push true (fun r => r.2.getD false) next) next

def instructions (rev : Bool) : Bool → T.Code
  | false => .pop false (fun r b => (r.1, b)) (.branch (fun r => r.2.isSome)
      (.load (fun r => T.read r.1 (r.2.getD false)) (T.emit (T.clear false)))
      (.load (fun r => (r.1, T.stop r.1))
        (T.emit (T.reset (if rev then .halt else .goto fun _ => true)))))
  | true => .pop true (fun r b => (r.1, b)) (.branch (fun r => r.2.isSome)
      (.push false (fun r => r.2.getD false) (T.clear true)) (T.reset .halt))

def machine (rev : Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := rev
  Γ := fun _ => Bool
  Λ := Bool
  main := false
  σ := T.Reg
  σFin := letI := T.finite; inferInstanceAs (Fintype (T.State × Option Bool))
  initialState := (T.start, none)
  m := T.instructions rev

noncomputable def clock : Polynomial Nat := 2 * X + 3

end Table

def identity : Table := ⟨Unit, inferInstance, (), fun _ b => ((), some b), fun _ => none⟩

def mark (b : Bool) : Table := ⟨Unit, inferInstance, (), fun _ _ => ((), none), fun _ => some b⟩

def untag : Table :=
  ⟨Bool, inferInstance, false, fun seen b => (seen || !b, if seen then some b else none), fun _ => none⟩

def countBits : Table := ⟨Unit, inferInstance, (), fun _ _ => ((), some true), fun _ => some false⟩

end NPOracle.BitStream
