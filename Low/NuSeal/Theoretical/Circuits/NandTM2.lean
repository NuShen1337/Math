import Theoretical.Circuits.NandMachineResources
import MathlibImports

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# A flat binary NAND evaluator in mathlib's finite TM2 model

The input is a unary arity header, exactly that many raw input bits, followed by
`NandMachine.codeBits` and `NandMachine.outputBits`. All six stacks have alphabet
`Bool`. Labels have only finite Boolean parameters; the sole scratch register
is `Option Bool`. Every transfer pops and pushes one cell. Addresses are consumed
in place from the input stack. No instruction duplicates, copies, tests, or
traverses a whole stack. The separate execution module proves the encoding
contract and canonical halt, including disposal of every auxiliary cell.

Constructing the initial encoded word from a typed circuit is an external AST
serialization boundary. The machine receives the actual serialized word; it
neither receives circuit syntax in its control nor evaluates a circuit in one
instruction. Correctness on malformed external encodings is not asserted.
-/
namespace NuSeal.NandTM2
open Turing
open NandMachine NandArithmetic Compiler

inductive Stack where
  | input | count | wires | zipper | reversed | output
  deriving DecidableEq, Fintype

inductive Label where
  | loadCount | loadInput | restoreInput | gates | leftScan
  | leftRestore (left : Bool)
  | rightScan (left : Bool)
  | rightRestore (left right : Bool)
  | nand (left right : Bool)
  | appendScan (bit : Bool)
  | appendRestore | outputs | outputScan
  | outputRewind (bit : Bool)
  | clearWires | reverseOutput
  deriving DecidableEq, Fintype

abbrev Register := Option Bool
abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Label Register
abbrev Cfg := TM2.Cfg (fun _ : Stack => Bool) Label Register

def tapes (p c w z r o : List Bool) : Stack → List Bool
  | .input => p | .count => c | .wires => w
  | .zipper => z | .reversed => r | .output => o

def cfg (l : Option Label) (p c w z r o : List Bool) : Cfg :=
  ⟨l, none, tapes p c w z r o⟩

@[simp] theorem update_input (p c w z r o y : List Bool) :
    Function.update (tapes p c w z r o) .input y = tapes y c w z r o := by
  funext k; cases k <;> rfl
@[simp] theorem update_count (p c w z r o y : List Bool) :
    Function.update (tapes p c w z r o) .count y = tapes p y w z r o := by
  funext k; cases k <;> rfl
@[simp] theorem update_wires (p c w z r o y : List Bool) :
    Function.update (tapes p c w z r o) .wires y = tapes p c y z r o := by
  funext k; cases k <;> rfl
@[simp] theorem update_zipper (p c w z r o y : List Bool) :
    Function.update (tapes p c w z r o) .zipper y = tapes p c w y r o := by
  funext k; cases k <;> rfl
@[simp] theorem update_reversed (p c w z r o y : List Bool) :
    Function.update (tapes p c w z r o) .reversed y = tapes p c w z y o := by
  funext k; cases k <;> rfl
@[simp] theorem update_output (p c w z r o y : List Bool) :
    Function.update (tapes p c w z r o) .output y = tapes p c w z r y := by
  funext k; cases k <;> rfl

@[simp] theorem tapes_input (p c w z r o : List Bool) : tapes p c w z r o .input = p := rfl
@[simp] theorem tapes_count (p c w z r o : List Bool) : tapes p c w z r o .count = c := rfl
@[simp] theorem tapes_wires (p c w z r o : List Bool) : tapes p c w z r o .wires = w := rfl
@[simp] theorem tapes_zipper (p c w z r o : List Bool) : tapes p c w z r o .zipper = z := rfl
@[simp] theorem tapes_reversed (p c w z r o : List Bool) : tapes p c w z r o .reversed = r := rfl
@[simp] theorem tapes_output (p c w z r o : List Bool) : tapes p c w z r o .output = o := rfl

/-- Every jump resets the scratch register. -/
def jump (l : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => l))
def stop : Stmt := .load (fun _ => none) .halt

def bitJump (f : Bool → Label) : Stmt :=
  .branch (fun r => r.getD false) (jump (f true)) (jump (f false))

/-- Move one cell or branch on an empty stack. Both targets are finite labels. -/
def move (src dst : Stack) (empty again : Label) : Stmt :=
  .pop src (fun _ h => h) (.branch Option.isSome
    (.push dst (fun r => r.getD false) (jump again)) (jump empty))

def program : Label → Stmt
  | .loadCount => .pop .input (fun _ h => h)
      (.branch (fun r => r.getD false)
        (.push .count (fun _ => true) (jump .loadCount)) (jump .loadInput))
  | .loadInput => .pop .count (fun _ h => h)
      (.branch Option.isSome
        (.pop .input (fun _ h => h)
          (.push .zipper (fun r => r.getD false) (jump .loadInput)))
        (jump .restoreInput))
  | .restoreInput => move .zipper .wires .gates .restoreInput
  | .gates => .pop .input (fun _ h => h)
      (.branch (fun r => r.getD false) (jump .leftScan) (jump .outputs))
  | .leftScan => .pop .input (fun _ h => h)
      (.branch (fun r => r.getD false)
        (move .wires .zipper .leftScan .leftScan)
        (.peek .wires (fun _ h => h) (bitJump .leftRestore)))
  | .leftRestore b => move .zipper .wires (.rightScan b) (.leftRestore b)
  | .rightScan b => .pop .input (fun _ h => h)
      (.branch (fun r => r.getD false)
        (move .wires .zipper (.rightScan b) (.rightScan b))
        (.peek .wires (fun _ h => h) (bitJump (.rightRestore b))))
  | .rightRestore a b => move .zipper .wires (.nand a b) (.rightRestore a b)
  | .nand a b => jump (.appendScan (!(a && b)))
  | .appendScan b => .pop .wires (fun _ h => h)
      (.branch Option.isSome (.push .zipper (fun r => r.getD false) (jump (.appendScan b)))
        (.push .wires (fun _ => b) (jump .appendRestore)))
  | .appendRestore => move .zipper .wires .gates .appendRestore
  | .outputs => .pop .input (fun _ h => h)
      (.branch (fun r => r.getD false) (jump .outputScan) (jump .clearWires))
  | .outputScan => .pop .input (fun _ h => h)
      (.branch (fun r => r.getD false)
        (move .wires .zipper .outputScan .outputScan)
        (.peek .wires (fun _ h => h) (bitJump .outputRewind)))
  | .outputRewind b => .pop .zipper (fun _ h => h)
      (.branch Option.isSome (.push .wires (fun r => r.getD false) (jump (.outputRewind b)))
        (.push .reversed (fun _ => b) (jump .outputs)))
  | .clearWires => .pop .wires (fun _ h => h)
      (.branch Option.isSome (jump .clearWires) (jump .reverseOutput))
  | .reverseOutput => .pop .reversed (fun _ h => h)
      (.branch Option.isSome (.push .output (fun r => r.getD false) (jump .reverseOutput)) stop)

def machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := fun _ => Bool
  Λ := Label
  main := .loadCount
  σ := Register
  initialState := none
  m := program

/-- Unlike the weak general FinTM2 signature, every alphabet here is finite. -/
instance machine_alphabet_finite (k : machine.K) : Fintype (machine.Γ k) :=
  inferInstanceAs (Fintype Bool)

abbrev step := TM2.step program

def run (n : Nat) (s : Cfg) : Option Cfg := (fun q => q.bind step)^[n] (some s)
@[simp] theorem run_zero (s : Cfg) : run 0 s = some s := rfl

theorem run_prepend {s t u : Cfg} {n : Nat} (h : step s = some t)
    (ht : run n t = some u) : run (n + 1) s = some u := by
  unfold run
  rw [Function.iterate_succ_apply]
  change (fun q => q.bind step)^[n] (step s) = some u
  rw [h]
  exact ht

theorem run_trans {s t u : Cfg} {a b : Nat} (h : run a s = some t)
    (ht : run b t = some u) : run (a + b) s = some u := by
  unfold run
  rw [Nat.add_comm a b, Function.iterate_add_apply]
  change (fun q => q.bind step)^[b] (run a s) = some u
  rw [h]
  exact ht

/-- The circuit and input are serialized together, before execution. -/
def encodeInput {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) : List Bool :=
  unaryBits (unary n) ++ List.ofFn x ++ codeBits (encodeProgram c.program) ++ outputBits (encodeOutputs c)

@[simp] theorem encodeInput_length {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    (encodeInput c x).length = n + (circuitBits c).length := by
  simp [encodeInput, circuitBits]
  omega

theorem init_eq (p : List Bool) :
    initList machine p = cfg (some .loadCount) p [] [] [] [] [] := by
  unfold initList machine cfg
  congr 1
  funext k; cases k <;> rfl

theorem halt_eq (o : List Bool) : haltList machine o = cfg none [] [] [] [] [] o := by
  unfold haltList machine cfg
  congr 1
  funext k; cases k <;> rfl

end NuSeal.NandTM2
