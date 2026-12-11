import Theoretical.Circuits.NandMachineExecution

/-!
# Certified clocks, encodings, and space for the structured NAND machine

The bit serialization here records actual self-delimiting unary addresses and
list tags. Its length is certified; this module does not claim a parser or
flat-bit-tape simulation. The execution theorem starts from the structured
registers in `initial`.
-/
namespace NuSeal.NandMachine
open Compiler NandArithmetic

/-- List/pair delimiters and unary cells of a gate list. -/
def codeCells : List Gate → Nat
  | [] => 0
  | (left, right) :: code => left.length + right.length + 3 + codeCells code

/-- List delimiters and unary cells of an output list. -/
def outputCells : List Unary → Nat
  | [] => 0
  | i :: outs => i.length + 2 + outputCells outs

/-- Stored bit/unary/list cells, excluding the bounded finite control label.
Unused storage may be forgotten at halt; no zeroing of a physical tape is claimed. -/
def cells : State → Nat
  | .inputScan bits rev code outs => bits.length + rev.length + codeCells code + outputCells outs
  | .inputRestore rev wires code outs => rev.length + wires.length + codeCells code + outputCells outs
  | .gates code outs wires => codeCells code + outputCells outs + wires.length
  | .leftScan i scan rev right code outs =>
      i.length + scan.length + rev.length + right.length + codeCells code + outputCells outs
  | .leftRestore _ rev scan right code outs =>
      1 + rev.length + scan.length + right.length + codeCells code + outputCells outs
  | .rightScan _ i scan rev code outs =>
      1 + i.length + scan.length + rev.length + codeCells code + outputCells outs
  | .rightRestore _ _ rev scan code outs =>
      2 + rev.length + scan.length + codeCells code + outputCells outs
  | .nand _ _ code outs wires => 2 + codeCells code + outputCells outs + wires.length
  | .appendScan scan rev _ code outs =>
      scan.length + rev.length + 1 + codeCells code + outputCells outs
  | .appendRestore rev wires code outs => rev.length + wires.length + codeCells code + outputCells outs
  | .outputs outs wires rev => outputCells outs + wires.length + rev.length
  | .outputScan i scan tableRev outs rev =>
      i.length + scan.length + tableRev.length + outputCells outs + rev.length
  | .outputRewind _ tableRev scan outs rev =>
      1 + tableRev.length + scan.length + outputCells outs + rev.length
  | .outputRestore rev result => rev.length + result.length
  | .halted result => result.length

/-- Every concrete transition creates at most one stored cell. -/
theorem next_cells_le {s t : State} (h : next s = some t) : cells t ≤ cells s + 1 := by
  cases s with
  | inputScan bits rev code outs =>
    cases bits <;> simp only [next, Option.some.injEq] at h <;> subst t <;> simp [cells]
    omega
  | inputRestore rev wires code outs => cases rev <;> simp only [next, Option.some.injEq] at h <;> subst t <;> simp [cells] <;> omega
  | gates code outs wires =>
    cases code with
    | nil =>
      simp only [next, Option.some.injEq] at h
      subst t
      simp [cells, codeCells]
    | cons g code =>
      cases g
      simp only [next, Option.some.injEq] at h
      subst t
      simp [cells, codeCells]
      omega
  | leftScan i scan rev right code outs =>
    cases i <;> cases scan <;> simp only [next, Option.some.injEq] at h <;> subst t <;> simp [cells] <;> omega
  | leftRestore left rev scan right code outs => cases rev <;> simp only [next, Option.some.injEq] at h <;> subst t <;> simp [cells] <;> omega
  | rightScan left i scan rev code outs =>
    cases i <;> cases scan <;> simp only [next, Option.some.injEq] at h <;> subst t <;> simp [cells] <;> omega
  | rightRestore left right rev scan code outs => cases rev <;> simp only [next, Option.some.injEq] at h <;> subst t <;> simp [cells] <;> omega
  | nand left right code outs wires =>
    simp only [next, Option.some.injEq] at h
    subst t
    simp [cells]
    omega
  | appendScan scan rev bit code outs =>
    cases scan <;> simp only [next, Option.some.injEq] at h <;> subst t <;> simp [cells]
    omega
  | appendRestore rev wires code outs => cases rev <;> simp only [next, Option.some.injEq] at h <;> subst t <;> simp [cells] <;> omega
  | outputs outs wires rev => cases outs <;> simp only [next, Option.some.injEq] at h <;> subst t <;> simp [cells, outputCells] <;> omega
  | outputScan i scan tableRev outs rev =>
    cases i <;> cases scan <;> simp only [next, Option.some.injEq] at h <;> subst t <;> simp [cells] <;> omega
  | outputRewind bit tableRev scan outs rev => cases tableRev <;> simp only [next, Option.some.injEq] at h <;> subst t <;> simp [cells] <;> omega
  | outputRestore rev result =>
    cases rev <;> simp only [next, Option.some.injEq] at h <;> subst t <;> simp [cells]
    omega
  | halted result => simp [next] at h

/-- The bound applies to every prefix, not just to the final answer. -/
theorem Executes.cells_le {s t : State} {steps : Nat} (h : Executes steps s t) :
    cells t ≤ cells s + steps := by
  induction h with
  | refl => omega
  | step hs h ih =>
    have hstep := next_cells_le hs
    omega

theorem lookupTime_le {n W : Nat} (i : Unary) (hi : i.length ≤ W) :
    lookupTime n i ≤ 2 * W + 2 := by
  have hm := Nat.min_le_left i.length n
  unfold lookupTime
  omega

theorem gateTime_le {n W : Nat} (g : Gate) (hn : n ≤ W)
    (hleft : g.1.length ≤ W) (hright : g.2.length ≤ W) :
    gateTime n g ≤ 6 * W + 8 := by
  have hl := lookupTime_le (n := n) g.1 hleft
  have hr := lookupTime_le (n := n) g.2 hright
  unfold gateTime
  omega

theorem codeTime_le (code : List Gate) (n W : Nat) (hn : n + code.length ≤ W)
    (hcode : ∀ g ∈ code, g.1.length ≤ W ∧ g.2.length ≤ W) :
    codeTime n code ≤ code.length * (6 * W + 8) := by
  induction code generalizing n with
  | nil => simp [codeTime]
  | cons g code ih =>
    have hg := hcode g (by simp)
    have hn' : n + 1 + code.length ≤ W := by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hn
    have hc := ih (n + 1) hn' (fun a ha => hcode a (by simp [ha]))
    have ht := gateTime_le g (by simpa using (show n ≤ W by simp only [List.length_cons] at hn; omega)) hg.1 hg.2
    simp only [codeTime, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem encodeProgram_indices {n m : Nat} (p : NandProgram n m) :
    ∀ g ∈ encodeProgram p, g.1.length < m ∧ g.2.length < m := by
  induction p with
  | inputs => simp [encodeProgram]
  | @step m p left right ih =>
    intro g hg
    simp only [encodeProgram, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · obtain ⟨hl, hr⟩ := ih g hg
      exact ⟨by omega, by omega⟩
    · simp only [unary_length]
      exact ⟨by omega, by omega⟩

theorem encodeOutputs_indices {n k : Nat} (c : Circuit n k) :
    ∀ i ∈ encodeOutputs c, i.length < c.wires := by
  intro i hi
  simp only [encodeOutputs, List.mem_ofFn] at hi
  obtain ⟨j, rfl⟩ := hi
  simp [(c.output j).isLt]

theorem outputsTime_le (outs : List Unary) (n W : Nat)
    (hout : ∀ i ∈ outs, i.length ≤ W) :
    outputsTime n outs ≤ outs.length * (2 * W + 4) + 2 := by
  induction outs with
  | nil => simp [outputsTime]
  | cons i outs ih =>
    have hi := lookupTime_le (n := n) i (hout i (by simp))
    have ho := ih (fun a ha => hout a (by simp [ha]))
    simp only [outputsTime, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Explicit multivariate polynomial for the genuine transition count. -/
def timeBound (inputs gates outputs : Nat) : Nat :=
  2 * inputs + gates * (6 * (inputs + gates) + 8) +
    outputs * (2 * (inputs + gates) + 4) + 5

theorem totalTime_le {n k : Nat} (c : Circuit n k) :
    totalTime c ≤ timeBound n c.gates k := by
  have hc := codeTime_le (encodeProgram c.program) n c.wires
    (by simp [← c.program.wire_count])
    (fun g hg => let h := encodeProgram_indices c.program g hg; ⟨h.1.le, h.2.le⟩)
  have ho := outputsTime_le (encodeOutputs c) c.wires c.wires
    (fun i hi => (encodeOutputs_indices c i hi).le)
  simp only [encodeProgram_length, encodeOutputs_length] at hc ho
  unfold totalTime timeBound Circuit.gates
  simp only [c.program.wire_count] at hc ho ⊢
  omega

theorem timeBound_le_quadratic (n g k : Nat) :
    timeBound n g k ≤ 16 * (n + g + k + 1) ^ 2 := by
  unfold timeBound
  nlinarith

/-- Exact output plus an explicit quadratic upper bound, with no semantic or
clock premises supplied by the caller. -/
theorem circuit_exec_polynomial {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    Executes (totalTime c) (initial c x) (.halted (List.ofFn (c.eval x))) ∧
      totalTime c ≤ 16 * (n + c.gates + k + 1) ^ 2 :=
  ⟨circuit_exec c x, (totalTime_le c).trans (timeBound_le_quadratic n c.gates k)⟩

/-- A unary integer uses one true bit per cell and a terminating false bit. -/
def unaryBits (i : Unary) : List Bool := i.map (fun _ => true) ++ [false]

def codeBits : List Gate → List Bool
  | [] => [false]
  | (left, right) :: code => true :: (unaryBits left ++ unaryBits right ++ codeBits code)

def outputBits : List Unary → List Bool
  | [] => [false]
  | i :: outs => true :: (unaryBits i ++ outputBits outs)

/-- Header/input arity, chronological gate list, then ordered output list.
This is a concrete encoding, not a claim that its parser executes in one step. -/
def circuitBits {n k : Nat} (c : Circuit n k) : List Bool :=
  unaryBits (unary n) ++ codeBits (encodeProgram c.program) ++ outputBits (encodeOutputs c)

@[simp] theorem unaryBits_length (i : Unary) : (unaryBits i).length = i.length + 1 := by
  simp [unaryBits]

@[simp] theorem codeBits_length (code : List Gate) : (codeBits code).length = codeCells code + 1 := by
  induction code with
  | nil => rfl
  | cons g code ih => cases g; simp [codeBits, codeCells, ih]; omega

@[simp] theorem outputBits_length (outs : List Unary) :
    (outputBits outs).length = outputCells outs + 1 := by
  induction outs with
  | nil => rfl
  | cons i outs ih => simp [outputBits, outputCells, ih]; omega

theorem circuitBits_length {n k : Nat} (c : Circuit n k) :
    (circuitBits c).length = n + codeCells (encodeProgram c.program) + outputCells (encodeOutputs c) + 3 := by
  simp [circuitBits]
  omega

theorem codeCells_le (code : List Gate) (W : Nat)
    (h : ∀ g ∈ code, g.1.length ≤ W ∧ g.2.length ≤ W) :
    codeCells code ≤ code.length * (2 * W + 3) := by
  induction code with
  | nil => simp [codeCells]
  | cons g code ih =>
    rcases g with ⟨left, right⟩
    obtain ⟨hl, hr⟩ := h (left, right) (by simp)
    simp only at hl hr
    have hc := ih (fun a ha => h a (by simp [ha]))
    simp only [codeCells, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem outputCells_le (outs : List Unary) (W : Nat)
    (h : ∀ i ∈ outs, i.length ≤ W) : outputCells outs ≤ outs.length * (W + 2) := by
  induction outs with
  | nil => simp [outputCells]
  | cons i outs ih =>
    have hi := h i (by simp)
    have ho := ih (fun a ha => h a (by simp [ha]))
    simp only [outputCells, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The explicit serialized circuit is polynomial in the source arity/gates/outputs. -/
theorem circuitBits_length_le {n k : Nat} (c : Circuit n k) :
    (circuitBits c).length ≤ n + c.gates * (2 * (n + c.gates) + 3) +
      k * (n + c.gates + 2) + 3 := by
  have hc := codeCells_le (encodeProgram c.program) c.wires
    (fun g hg => let h := encodeProgram_indices c.program g hg; ⟨h.1.le, h.2.le⟩)
  have ho := outputCells_le (encodeOutputs c) c.wires
    (fun i hi => (encodeOutputs_indices c i hi).le)
  simp only [encodeProgram_length, encodeOutputs_length, c.program.wire_count] at hc ho
  rw [circuitBits_length]
  unfold Circuit.gates
  omega

/-- The code/output constructor count alone is bounded by stored cells. -/
theorem code_length_le_cells (code : List Gate) : code.length ≤ codeCells code := by
  induction code with
  | nil => rfl
  | cons g code ih => cases g; simp only [List.length_cons, codeCells]; omega

theorem output_length_le_cells (outs : List Unary) : outs.length ≤ outputCells outs := by
  induction outs with
  | nil => rfl
  | cons i outs ih => simp only [List.length_cons, outputCells]; omega

theorem sourceSize_le_encodedLength {n k : Nat} (c : Circuit n k) :
    n + c.gates + k + 1 ≤ (circuitBits c).length := by
  have hc := code_length_le_cells (encodeProgram c.program)
  have ho := output_length_le_cells (encodeOutputs c)
  simp only [encodeProgram_length, encodeOutputs_length] at hc ho
  rw [circuitBits_length]
  unfold Circuit.gates
  omega

/-- The unary input-arity header already pays for all input bits. -/
theorem input_length_le_encodedLength {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    (List.ofFn x).length = n ∧ n ≤ (circuitBits c).length := by
  have h := sourceSize_le_encodedLength c
  exact ⟨List.length_ofFn, by omega⟩

/-- Polynomial time as a function of the actual serialized circuit length.
This certifies execution after structural loading, not the unimplemented parser. -/
theorem totalTime_le_encodedLength {n k : Nat} (c : Circuit n k) :
    totalTime c ≤ 16 * (circuitBits c).length ^ 2 := by
  have h := sourceSize_le_encodedLength c
  exact ((totalTime_le c).trans (timeBound_le_quadratic n c.gates k)).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h 2))

/-- Raw input bit length plus serialized circuit length is also a valid size parameter. -/
theorem totalTime_le_combinedLength {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    totalTime c ≤ 16 * ((List.ofFn x).length + (circuitBits c).length) ^ 2 := by
  exact (totalTime_le_encodedLength c).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.le_add_left _ _) 2))

@[simp] theorem initial_cells {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    cells (initial c x) = n + codeCells (encodeProgram c.program) + outputCells (encodeOutputs c) := by
  simp [initial, cells]

/-- Determinism and absence of halt transitions bound every reachable prefix. -/
theorem Executes.prefix_time_le {s u v : State} {a b : Nat}
    (ht : Executes a s u) (hu : next u = none) (hp : Executes b s v) : b ≤ a := by
  induction ht generalizing b v with
  | refl =>
    cases hp with
    | refl => rfl
    | step hn _ => simp [hu] at hn
  | @step s w u a hn h ih =>
    cases hp with
    | refl => omega
    | @step _ w' _ b hn' h' =>
      have hw := next_deterministic hn hn'
      subst w'
      have hb := ih hu h'
      omega

/-- Every trace from a circuit's initial state is at most the certified length. -/
theorem circuit_prefix_time {n k : Nat} (c : Circuit n k) (x : Fin n → Bool)
    {t : Nat} {s : State} (h : Executes t (initial c x) s) : t ≤ totalTime c :=
  (circuit_exec c x).prefix_time_le rfl h

/-- All intermediate configurations of the certified run have polynomial space.
The explicit serialized length pays for the initial structured registers. -/
theorem circuit_prefix_space {n k : Nat} (c : Circuit n k) (x : Fin n → Bool)
    {t : Nat} {s : State} (h : Executes t (initial c x) s) (ht : t ≤ totalTime c) :
    cells s ≤ (circuitBits c).length + 16 * (n + c.gates + k + 1) ^ 2 := by
  have hs := h.cells_le
  have hb := (totalTime_le c).trans (timeBound_le_quadratic n c.gates k)
  rw [initial_cells] at hs
  rw [circuitBits_length]
  omega

/-- The space certificate needs no clock or semantic assumption, only the
actual concrete reachability trace; malformed or padded traces cannot arise. -/
theorem circuit_reachable_space {n k : Nat} (c : Circuit n k) (x : Fin n → Bool)
    {t : Nat} {s : State} (h : Executes t (initial c x) s) :
    cells s ≤ (circuitBits c).length + 16 * (circuitBits c).length ^ 2 := by
  have hs := h.cells_le
  have ht := circuit_prefix_time c x h
  have hb := totalTime_le_encodedLength c
  rw [initial_cells] at hs
  have he := circuitBits_length c
  omega

end NuSeal.NandMachine
