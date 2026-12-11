import Theoretical.Circuits.NandArithmetic

/-!
# A concrete unary-index NAND list machine

This is a deterministic, first-order bit/list machine. Each step examines a
fixed number of list constructors and reads/writes at most a fixed number of
bits/cells. Unbounded list registers are never duplicated. Wire lookup moves
one bit at a time into a zipper stack and rewinds one bit at a time afterwards.
Table append, input loading and output reversal likewise have explicit steps.

The input is already a structured list of gates and unary wire indices. The
source-to-list representation and its size are certified below; parsing an
external binary file, a binary-tape simulation of the structured registers,
and the other wrapper leaves remain separate obligations. No wall-clock
measurement or arbitrary supplied semantic transition is used here.
-/
namespace NuSeal.NandMachine
open Compiler NandArithmetic

abbrev Unary := List Unit
abbrev Gate := Unary × Unary

def unary (n : Nat) : Unary := List.replicate n ()

@[simp] theorem unary_length (n : Nat) : (unary n).length = n := by simp [unary]

/-- Total reference lookup. Out-of-range indices return false. -/
def readBit : Unary → List Bool → Bool
  | [], bits => bits.headD false
  | _ :: i, bits => readBit i bits.tail

@[simp] theorem readBit_unary (n : Nat) (bits : List Bool) :
    readBit (unary n) bits = bits[n]?.getD false := by
  induction n generalizing bits with
  | zero => cases bits <;> simp [unary, readBit]
  | succ n ih =>
    simp only [unary, List.replicate_succ, readBit]
    change readBit (unary n) bits.tail = _
    rw [ih]
    cases bits <;> rfl

@[simp] theorem readBit_ofFn {n : Nat} (f : Fin n → Bool) (i : Fin n) :
    readBit (unary i.val) (List.ofFn f) = f i := by
  simp [i.isLt]

/-- All constructors are finite control labels plus bit/list registers. -/
inductive State where
  | inputScan (bits rev : List Bool) (code : List Gate) (outs : List Unary)
  | inputRestore (rev wires : List Bool) (code : List Gate) (outs : List Unary)
  | gates (code : List Gate) (outs : List Unary) (wires : List Bool)
  | leftScan (index : Unary) (scan rev : List Bool) (right : Unary)
      (code : List Gate) (outs : List Unary)
  | leftRestore (left : Bool) (rev scan : List Bool) (right : Unary)
      (code : List Gate) (outs : List Unary)
  | rightScan (left : Bool) (index : Unary) (scan rev : List Bool)
      (code : List Gate) (outs : List Unary)
  | rightRestore (left right : Bool) (rev scan : List Bool)
      (code : List Gate) (outs : List Unary)
  | nand (left right : Bool) (code : List Gate) (outs : List Unary) (wires : List Bool)
  | appendScan (scan rev : List Bool) (bit : Bool) (code : List Gate) (outs : List Unary)
  | appendRestore (rev wires : List Bool) (code : List Gate) (outs : List Unary)
  | outputs (outs : List Unary) (wires rev : List Bool)
  | outputScan (index : Unary) (scan tableRev : List Bool) (outs : List Unary) (rev : List Bool)
  | outputRewind (bit : Bool) (tableRev scan : List Bool) (outs : List Unary) (rev : List Bool)
  | outputRestore (rev result : List Bool)
  | halted (result : List Bool)
  deriving DecidableEq, Repr

/-- The actual machine instruction function. No instruction evaluates a circuit,
looks up an arbitrary wire in one step, or appends an entire list in one step. -/
def next : State → Option State
  | .inputScan (b :: bits) rev code outs => some (.inputScan bits (b :: rev) code outs)
  | .inputScan [] rev code outs => some (.inputRestore rev [] code outs)
  | .inputRestore (b :: rev) wires code outs => some (.inputRestore rev (b :: wires) code outs)
  | .inputRestore [] wires code outs => some (.gates code outs wires)
  | .gates ((left, right) :: code) outs wires =>
      some (.leftScan left wires [] right code outs)
  | .gates [] outs wires => some (.outputs outs wires [])
  | .leftScan (_ :: i) (b :: scan) rev right code outs =>
      some (.leftScan i scan (b :: rev) right code outs)
  | .leftScan (_ :: i) [] rev right code outs => some (.leftScan i [] rev right code outs)
  | .leftScan [] scan rev right code outs =>
      some (.leftRestore (scan.headD false) rev scan right code outs)
  | .leftRestore left (b :: rev) scan right code outs =>
      some (.leftRestore left rev (b :: scan) right code outs)
  | .leftRestore left [] scan right code outs => some (.rightScan left right scan [] code outs)
  | .rightScan left (_ :: i) (b :: scan) rev code outs =>
      some (.rightScan left i scan (b :: rev) code outs)
  | .rightScan left (_ :: i) [] rev code outs => some (.rightScan left i [] rev code outs)
  | .rightScan left [] scan rev code outs =>
      some (.rightRestore left (scan.headD false) rev scan code outs)
  | .rightRestore left right (b :: rev) scan code outs =>
      some (.rightRestore left right rev (b :: scan) code outs)
  | .rightRestore left right [] scan code outs => some (.nand left right code outs scan)
  | .nand left right code outs wires =>
      some (.appendScan wires [] (!(left && right)) code outs)
  | .appendScan (b :: scan) rev bit code outs =>
      some (.appendScan scan (b :: rev) bit code outs)
  | .appendScan [] rev bit code outs => some (.appendRestore rev [bit] code outs)
  | .appendRestore (b :: rev) wires code outs =>
      some (.appendRestore rev (b :: wires) code outs)
  | .appendRestore [] wires code outs => some (.gates code outs wires)
  | .outputs (i :: outs) wires rev => some (.outputScan i wires [] outs rev)
  | .outputs [] _ rev => some (.outputRestore rev [])
  | .outputScan (_ :: i) (b :: scan) tableRev outs rev =>
      some (.outputScan i scan (b :: tableRev) outs rev)
  | .outputScan (_ :: i) [] tableRev outs rev => some (.outputScan i [] tableRev outs rev)
  | .outputScan [] scan tableRev outs rev =>
      some (.outputRewind (scan.headD false) tableRev scan outs rev)
  | .outputRewind bit (b :: tableRev) scan outs rev =>
      some (.outputRewind bit tableRev (b :: scan) outs rev)
  | .outputRewind bit [] scan outs rev => some (.outputs outs scan (bit :: rev))
  | .outputRestore (b :: rev) result => some (.outputRestore rev (b :: result))
  | .outputRestore [] result => some (.halted result)
  | .halted _ => none

/-- Closed, exact-length execution of the concrete instruction function. -/
inductive Executes : Nat → State → State → Prop
  | refl (s : State) : Executes 0 s s
  | step {s u v : State} {t : Nat} : next s = some u → Executes t u v → Executes (t + 1) s v

theorem Executes.one {s u : State} (h : next s = some u) : Executes 1 s u :=
  .step h (.refl u)

theorem Executes.trans {s u v : State} {a b : Nat}
    (h : Executes a s u) (h' : Executes b u v) : Executes (a + b) s v := by
  induction h with
  | refl => simpa using h'
  | step hs h ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Executes.step hs (ih h')

theorem next_deterministic {s u v : State} (hu : next s = some u)
    (hv : next s = some v) : u = v := Option.some.inj (hu.symm.trans hv)

theorem Executes.terminal_unique {s u v : State} {a b : Nat}
    (hx : Executes a s u) (hy : Executes b s v) (hu : next u = none)
    (hv : next v = none) : a = b ∧ u = v := by
  induction hx generalizing b v with
  | refl =>
    cases hy with
    | refl => exact ⟨rfl, rfl⟩
    | step h _ => simp [hu] at h
  | @step s w u t hs h ih =>
    cases hy with
    | refl => simp [hv] at hs
    | @step _ w' _ t' hs' h' =>
      have hw := next_deterministic hs hs'
      subst w'
      obtain ⟨ht, ho⟩ := ih h' hu hv
      exact ⟨congrArg Nat.succ ht, ho⟩

theorem Executes.halted_unique {s : State} {a b : Nat} {x y : List Bool}
    (hx : Executes a s (.halted x)) (hy : Executes b s (.halted y)) : a = b ∧ x = y := by
  obtain ⟨ht, ho⟩ := hx.terminal_unique hy rfl rfl
  exact ⟨ht, State.halted.inj ho⟩

/-- Reference semantics of the structured instruction list, independent of the
machine and used only in proofs. -/
def evalCode : List Gate → List Bool → List Bool
  | [], wires => wires
  | (left, right) :: code, wires =>
      evalCode code (wires ++ [!(readBit left wires && readBit right wires)])

def encodeProgram {n m : Nat} : NandProgram n m → List Gate
  | .inputs _ => []
  | .step p left right => encodeProgram p ++ [(unary left.val, unary right.val)]

def encodeOutputs {n k : Nat} (c : Circuit n k) : List Unary :=
  List.ofFn (fun i => unary (c.output i).val)

def initial {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) : State :=
  .inputScan (List.ofFn x) [] (encodeProgram c.program) (encodeOutputs c)

theorem evalCode_append (p q : List Gate) (wires : List Bool) :
    evalCode (p ++ q) wires = evalCode q (evalCode p wires) := by
  induction p generalizing wires with
  | nil => rfl
  | cons g p ih => cases g; exact ih _

@[simp] theorem evalCode_length (code : List Gate) (wires : List Bool) :
    (evalCode code wires).length = wires.length + code.length := by
  induction code generalizing wires with
  | nil => simp [evalCode]
  | cons g code ih => cases g; simp [evalCode, ih]; omega

@[simp] theorem encodeProgram_length {n m : Nat} (p : NandProgram n m) :
    (encodeProgram p).length = p.gates := by
  induction p with
  | inputs => rfl
  | step p left right ih => simp [encodeProgram, NandProgram.gates, ih]

@[simp] theorem encodeOutputs_length {n k : Nat} (c : Circuit n k) :
    (encodeOutputs c).length = k := by simp [encodeOutputs]

theorem evalCode_encodeProgram {n m : Nat} (p : NandProgram n m) (x : Fin n → Bool) :
    evalCode (encodeProgram p) (List.ofFn x) = List.ofFn (p.eval x) := by
  induction p with
  | inputs => rfl
  | @step m p left right ih =>
    rw [encodeProgram, evalCode_append, ih]
    simp only [evalCode, readBit_ofFn, NandProgram.eval]
    rw [List.ofFn_succ']
    simp

theorem outputs_encode_correct {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    (encodeOutputs c).map (fun i => readBit i (evalCode (encodeProgram c.program) (List.ofFn x))) =
      List.ofFn (c.eval x) := by
  rw [evalCode_encodeProgram]
  simp only [encodeOutputs, List.map_ofFn]
  congr 1
  funext i
  exact readBit_ofFn _ _

end NuSeal.NandMachine
