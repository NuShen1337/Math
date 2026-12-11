import Theoretical.Circuits.NandMachine

/-! # Exact transition counts for the concrete NAND list machine -/
namespace NuSeal.NandMachine
open Compiler NandArithmetic

theorem inputRestore_exec (rev wires : List Bool) (code : List Gate) (outs : List Unary) :
    Executes (rev.length + 1) (.inputRestore rev wires code outs)
      (.gates code outs (rev.reverse ++ wires)) := by
  induction rev generalizing wires with
  | nil => exact .one rfl
  | cons b rev ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      Executes.step (s := .inputRestore (b :: rev) wires code outs) rfl (ih (b :: wires))

theorem inputScan_exec (bits rev : List Bool) (code : List Gate) (outs : List Unary) :
    Executes (bits.length + 1) (.inputScan bits rev code outs)
      (.inputRestore (bits.reverse ++ rev) [] code outs) := by
  induction bits generalizing rev with
  | nil => exact .one rfl
  | cons b bits ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      Executes.step (s := .inputScan (b :: bits) rev code outs) rfl (ih (b :: rev))

theorem input_exec (bits : List Bool) (code : List Gate) (outs : List Unary) :
    Executes (2 * bits.length + 2) (.inputScan bits [] code outs) (.gates code outs bits) := by
  have h := (inputScan_exec bits [] code outs).trans
    (inputRestore_exec (bits.reverse ++ []) [] code outs)
  simpa [Nat.mul_comm, Nat.mul_two, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

theorem leftScan_exec (i : Unary) (scan rev : List Bool) (right : Unary)
    (code : List Gate) (outs : List Unary) :
    Executes (i.length + 1) (.leftScan i scan rev right code outs)
      (.leftRestore (readBit i scan) ((scan.take i.length).reverse ++ rev)
        (scan.drop i.length) right code outs) := by
  induction i generalizing scan rev with
  | nil => exact .one rfl
  | cons u i ih =>
    cases scan with
    | nil =>
      simpa [readBit, Nat.add_assoc] using
        Executes.step (s := .leftScan (u :: i) [] rev right code outs) rfl (ih [] rev)
    | cons b scan =>
      simpa [readBit, List.reverse_cons, List.append_assoc, Nat.add_assoc] using
        Executes.step (s := .leftScan (u :: i) (b :: scan) rev right code outs) rfl (ih scan (b :: rev))

theorem leftRestore_exec (left : Bool) (rev scan : List Bool) (right : Unary)
    (code : List Gate) (outs : List Unary) :
    Executes (rev.length + 1) (.leftRestore left rev scan right code outs)
      (.rightScan left right (rev.reverse ++ scan) [] code outs) := by
  induction rev generalizing scan with
  | nil => exact .one rfl
  | cons b rev ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      Executes.step (s := .leftRestore left (b :: rev) scan right code outs) rfl (ih (b :: scan))

/-- Each scanned unary address cell and each bitwise rewind has its own step. -/
def lookupTime (wireCount : Nat) (index : Unary) : Nat :=
  index.length + min index.length wireCount + 2

theorem left_exec (i : Unary) (wires : List Bool) (right : Unary)
    (code : List Gate) (outs : List Unary) :
    Executes (lookupTime wires.length i) (.leftScan i wires [] right code outs)
      (.rightScan (readBit i wires) right wires [] code outs) := by
  have h := (leftScan_exec i wires [] right code outs).trans
    (leftRestore_exec (readBit i wires) ((wires.take i.length).reverse ++ [])
      (wires.drop i.length) right code outs)
  convert h using 1 <;> simp [lookupTime, List.take_append_drop]
  omega

theorem rightScan_exec (left : Bool) (i : Unary) (scan rev : List Bool)
    (code : List Gate) (outs : List Unary) :
    Executes (i.length + 1) (.rightScan left i scan rev code outs)
      (.rightRestore left (readBit i scan) ((scan.take i.length).reverse ++ rev)
        (scan.drop i.length) code outs) := by
  induction i generalizing scan rev with
  | nil => exact .one rfl
  | cons u i ih =>
    cases scan with
    | nil =>
      simpa [readBit, Nat.add_assoc] using
        Executes.step (s := .rightScan left (u :: i) [] rev code outs) rfl (ih [] rev)
    | cons b scan =>
      simpa [readBit, List.reverse_cons, List.append_assoc, Nat.add_assoc] using
        Executes.step (s := .rightScan left (u :: i) (b :: scan) rev code outs) rfl (ih scan (b :: rev))

theorem rightRestore_exec (left right : Bool) (rev scan : List Bool)
    (code : List Gate) (outs : List Unary) :
    Executes (rev.length + 1) (.rightRestore left right rev scan code outs)
      (.nand left right code outs (rev.reverse ++ scan)) := by
  induction rev generalizing scan with
  | nil => exact .one rfl
  | cons b rev ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      Executes.step (s := .rightRestore left right (b :: rev) scan code outs) rfl (ih (b :: scan))

theorem right_exec (left : Bool) (i : Unary) (wires : List Bool)
    (code : List Gate) (outs : List Unary) :
    Executes (lookupTime wires.length i) (.rightScan left i wires [] code outs)
      (.nand left (readBit i wires) code outs wires) := by
  have h := (rightScan_exec left i wires [] code outs).trans
    (rightRestore_exec left (readBit i wires) ((wires.take i.length).reverse ++ [])
      (wires.drop i.length) code outs)
  convert h using 1 <;> simp [lookupTime, List.take_append_drop]
  omega

theorem appendRestore_exec (rev wires : List Bool) (code : List Gate) (outs : List Unary) :
    Executes (rev.length + 1) (.appendRestore rev wires code outs)
      (.gates code outs (rev.reverse ++ wires)) := by
  induction rev generalizing wires with
  | nil => exact .one rfl
  | cons b rev ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      Executes.step (s := .appendRestore (b :: rev) wires code outs) rfl (ih (b :: wires))

theorem appendScan_exec (scan rev : List Bool) (bit : Bool) (code : List Gate) (outs : List Unary) :
    Executes (scan.length + 1) (.appendScan scan rev bit code outs)
      (.appendRestore (scan.reverse ++ rev) [bit] code outs) := by
  induction scan generalizing rev with
  | nil => exact .one rfl
  | cons b scan ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      Executes.step (s := .appendScan (b :: scan) rev bit code outs) rfl (ih (b :: rev))

theorem append_exec (wires : List Bool) (bit : Bool) (code : List Gate) (outs : List Unary) :
    Executes (2 * wires.length + 2) (.appendScan wires [] bit code outs)
      (.gates code outs (wires ++ [bit])) := by
  have h := (appendScan_exec wires [] bit code outs).trans
    (appendRestore_exec (wires.reverse ++ []) [bit] code outs)
  simpa [Nat.mul_comm, Nat.mul_two, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

def gateTime (wireCount : Nat) (gate : Gate) : Nat :=
  lookupTime wireCount gate.1 + lookupTime wireCount gate.2 + 2 * wireCount + 4

theorem gate_exec (left right : Unary) (code : List Gate) (outs : List Unary) (wires : List Bool) :
    Executes (gateTime wires.length (left, right)) (.gates ((left, right) :: code) outs wires)
      (.gates code outs (wires ++ [!(readBit left wires && readBit right wires)])) := by
  have h₁ := Executes.one (s := .gates ((left, right) :: code) outs wires) rfl
  have h₂ := left_exec left wires right code outs
  have h₃ := right_exec (readBit left wires) right wires code outs
  have h₄ := Executes.one (s := .nand (readBit left wires) (readBit right wires) code outs wires) rfl
  have h₅ := append_exec wires (!(readBit left wires && readBit right wires)) code outs
  have h := (((h₁.trans h₂).trans h₃).trans h₄).trans h₅
  convert h using 1
  simp [gateTime]
  omega

def codeTime : Nat → List Gate → Nat
  | _, [] => 0
  | n, gate :: code => gateTime n gate + codeTime (n + 1) code

theorem code_exec (code : List Gate) (outs : List Unary) (wires : List Bool) :
    Executes (codeTime wires.length code) (.gates code outs wires)
      (.gates [] outs (evalCode code wires)) := by
  induction code generalizing wires with
  | nil => exact .refl _
  | cons gate code ih =>
    rcases gate with ⟨left, right⟩
    simpa [codeTime, evalCode] using
      (gate_exec left right code outs wires).trans
        (ih (wires ++ [!(readBit left wires && readBit right wires)]))

theorem outputScan_exec (i : Unary) (scan tableRev : List Bool) (outs : List Unary) (rev : List Bool) :
    Executes (i.length + 1) (.outputScan i scan tableRev outs rev)
      (.outputRewind (readBit i scan) ((scan.take i.length).reverse ++ tableRev)
        (scan.drop i.length) outs rev) := by
  induction i generalizing scan tableRev with
  | nil => exact .one rfl
  | cons u i ih =>
    cases scan with
    | nil =>
      simpa [readBit, Nat.add_assoc] using
        Executes.step (s := .outputScan (u :: i) [] tableRev outs rev) rfl (ih [] tableRev)
    | cons b scan =>
      simpa [readBit, List.reverse_cons, List.append_assoc, Nat.add_assoc] using
        Executes.step (s := .outputScan (u :: i) (b :: scan) tableRev outs rev) rfl (ih scan (b :: tableRev))

theorem outputRewind_exec (bit : Bool) (tableRev scan : List Bool) (outs : List Unary) (rev : List Bool) :
    Executes (tableRev.length + 1) (.outputRewind bit tableRev scan outs rev)
      (.outputs outs (tableRev.reverse ++ scan) (bit :: rev)) := by
  induction tableRev generalizing scan with
  | nil => exact .one rfl
  | cons b tableRev ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      Executes.step (s := .outputRewind bit (b :: tableRev) scan outs rev) rfl (ih (b :: scan))

theorem output_lookup_exec (i : Unary) (wires : List Bool) (outs : List Unary) (rev : List Bool) :
    Executes (lookupTime wires.length i) (.outputScan i wires [] outs rev)
      (.outputs outs wires (readBit i wires :: rev)) := by
  have h := (outputScan_exec i wires [] outs rev).trans
    (outputRewind_exec (readBit i wires) ((wires.take i.length).reverse ++ [])
      (wires.drop i.length) outs rev)
  convert h using 1 <;> simp [lookupTime, List.take_append_drop]
  omega

theorem outputsScan_exec (outs : List Unary) (wires rev : List Bool) :
    Executes ((outs.map (fun i => lookupTime wires.length i + 1)).sum + 1)
      (.outputs outs wires rev)
      (.outputRestore ((outs.map (fun i => readBit i wires)).reverse ++ rev) []) := by
  induction outs generalizing rev with
  | nil => exact .one rfl
  | cons i outs ih =>
    have h₁ := Executes.one (s := .outputs (i :: outs) wires rev) rfl
    have h₂ := output_lookup_exec i wires outs rev
    have h₃ := ih (readBit i wires :: rev)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (h₁.trans h₂).trans h₃

theorem outputRestore_exec (rev result : List Bool) :
    Executes (rev.length + 1) (.outputRestore rev result) (.halted (rev.reverse ++ result)) := by
  induction rev generalizing result with
  | nil => exact .one rfl
  | cons b rev ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      Executes.step (s := .outputRestore (b :: rev) result) rfl (ih (b :: result))

def outputsTime (wireCount : Nat) (outs : List Unary) : Nat :=
  (outs.map (fun i => lookupTime wireCount i + 1)).sum + outs.length + 2

theorem outputs_exec (outs : List Unary) (wires : List Bool) :
    Executes (outputsTime wires.length outs) (.outputs outs wires [])
      (.halted (outs.map (fun i => readBit i wires))) := by
  have h := (outputsScan_exec outs wires []).trans
    (outputRestore_exec ((outs.map (fun i => readBit i wires)).reverse ++ []) [])
  convert h using 1 <;> simp [outputsTime]
  omega

/-- The exact count of genuine machine transitions, including input and output. -/
def totalTime {n k : Nat} (c : Circuit n k) : Nat :=
  2 * n + 2 + codeTime n (encodeProgram c.program) + 1 +
    outputsTime c.wires (encodeOutputs c)

/-- The machine halts on every input, returns exactly the original circuit's
bits, and executes the explicit data-independent number of transitions. -/
theorem circuit_exec {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    Executes (totalTime c) (initial c x) (.halted (List.ofFn (c.eval x))) := by
  have h₁ := input_exec (List.ofFn x) (encodeProgram c.program) (encodeOutputs c)
  have h₂ := code_exec (encodeProgram c.program) (encodeOutputs c) (List.ofFn x)
  have h₃ := Executes.one (s := .gates [] (encodeOutputs c)
    (evalCode (encodeProgram c.program) (List.ofFn x))) rfl
  have h₄ := outputs_exec (encodeOutputs c) (evalCode (encodeProgram c.program) (List.ofFn x))
  have h := ((h₁.trans h₂).trans h₃).trans h₄
  rw [outputs_encode_correct] at h
  simpa [totalTime, initial, ← c.program.wire_count] using h

/-- Every completed execution has exactly the certified count and result. -/
theorem circuit_exec_iff {n k : Nat} (c : Circuit n k) (x : Fin n → Bool)
    (t : Nat) (bits : List Bool) :
    Executes t (initial c x) (.halted bits) ↔ t = totalTime c ∧ bits = List.ofFn (c.eval x) := by
  constructor
  · intro h
    exact h.halted_unique (circuit_exec c x)
  · rintro ⟨rfl, rfl⟩
    exact circuit_exec c x

end NuSeal.NandMachine
