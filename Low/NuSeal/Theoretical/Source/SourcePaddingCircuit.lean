import Theoretical.Source.SourcePaddingCircuitPoint
import Theoretical.Source.SourcePaddingCircuitHash

/-!
# Concrete equal-capacity source, affine-mask, and unrestricted point code

Both branches compile to ordinary NAND syntax at one public gate count. The
execution interface supplies its own two constant pins: its input is exactly
the original unrestricted raw word, never a larger externally pinned domain.
The source branch receives only the matrix, full affine tape/menu slot, and
mask. Its compiler does not receive an isolated witness.
-/
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace NuSeal.SourcePaddingCircuit
open NandArithmetic SourceEncoding UniversalNand
open scoped BigOperators

/-- A genuinely finite source-instance family. -/
abbrev Instance (r t : Nat) := Fin t → Fin r → Bool

/-- Boolean source data is mapped into the original integer matrix. -/
def matrix {r t : Nat} (a : Instance r t) : Fin t → Fin r → Int :=
  fun j i => if a j i then 1 else 0

theorem matrix_binary {r t : Nat} (a : Instance r t) : BinaryMatrix (matrix a) := by
  intro j i
  cases ha : a j i <;> simp [matrix, ha]

def verify {r d t : Nat} (B F : Nat) (a : Instance r t) :
    BinaryWord (SourceEncoding.bitLength r d B) → Bool := sourceVerifier B F (matrix a)

/-- The complete original mask, affine-prefix, and source NAND graph. -/
def sourceCircuit {r d t : Nat} (B F : Nat) (a : Instance r t)
    (h : IsolationOutcome (SourceEncoding.bitLength r d B)) (eta : BinaryWord (SourceEncoding.bitLength r d B)) :
    Circuit (SourceEncoding.bitLength r d B + 2) 1 :=
  (maskCircuit eta).comp
    (((SourceCircuit.circuit (d := d) B F (matrix a)).fanout (hashCircuit h)).comp Circuit.and)

private theorem and_append_single (a b : Fin 1 → Bool) :
    Circuit.and.eval (Fin.append a b) 0 = (a 0 && b 0) := by
  simp [Fin.append, Fin.addCases]

/-- Constants are appended internally before either branch executes. -/
theorem sourceCircuit_eval {r d t : Nat} (B F : Nat) (a : Instance r t)
    (h : IsolationOutcome (SourceEncoding.bitLength r d B)) (eta u : BinaryWord (SourceEncoding.bitLength r d B)) :
    (sourceCircuit (d := d) B F a h eta).eval (rawInputs (fun i => bitToBool (u i))) 0 =
      maskedSourceVerifier (verify (d := d) B F a) h eta u := by
  simp only [sourceCircuit, Circuit.eval_comp, maskCircuit_eval,
    Circuit.eval_fanout, and_append_single]
  rw [hashCircuit_eval]
  rw [show rawInputs (fun i => bitToBool ((u + eta) i)) =
      SourceCircuit.rawInputs (fun i => bitToBool ((u + eta) i)) from rfl]
  rw [SourceCircuit.circuit_eval_binaryWord B F (matrix a) (matrix_binary a)]
  rfl

/-- The exact next-power-of-two menu has linear length, including ell=0. -/
theorem isolationMenuLength_le_linear (ell : Nat) :
    isolationMenuLength ell ≤ 2 * (ell + 1) := by
  cases ell with
  | zero => simp [isolationMenuLength, nextPowerOfTwo]
  | succ ell =>
    have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (x := ell + 1 + 1) (by omega)
    have hp := Nat.clog_pos (by decide : 1 < 2) (n := ell + 1 + 1) (by omega)
    have he : Nat.clog 2 (ell + 1 + 1) = (Nat.clog 2 (ell + 1 + 1)).pred + 1  := (Nat.succ_pred_eq_of_pos hp).symm
    unfold isolationMenuLength nextPowerOfTwo
    rw [he, pow_succ]
    omega

/-- One capacity for all matrices, masks, full tapes, menu slots, and raw points. -/
def capacity (r d t B : Nat) : Nat :=
  SourceCircuit.sourcePad r d t B + 4 * SourceEncoding.bitLength r d B +
    2 * (SourceEncoding.bitLength r d B + 1) * (4 * SourceEncoding.bitLength r d B + 3) + 2

theorem sourceCircuit_gates_le {r d t : Nat} (B F : Nat) (a : Instance r t)
    (h : IsolationOutcome (SourceEncoding.bitLength r d B)) (eta : BinaryWord (SourceEncoding.bitLength r d B)) :
    (sourceCircuit (d := d) B F a h eta).gates ≤ capacity r d t B := by
  simp only [sourceCircuit, Circuit.gates_comp, Circuit.gates_fanout, Circuit.gates_and]
  have hm := maskCircuit_gates_le eta
  have hs := SourceCircuit.circuit_gates_le (d := d) B F (matrix a)
  have hh := hashCircuit_gates_le h
  have hl := Nat.mul_le_mul_right (4 * SourceEncoding.bitLength r d B + 3)
    (isolationMenuLength_le_linear (SourceEncoding.bitLength r d B))
  unfold capacity
  omega

/-- Branch choice changes descriptor data, but not the raw-input arity. -/
def programCircuit {r d t : Nat} (B F : Nat) :
    SourceProgram (Instance r t) (SourceEncoding.bitLength r d B) → Circuit (SourceEncoding.bitLength r d B + 2) 1
  | .source a h eta => sourceCircuit (d := d) B F a h eta
  | .point p => pointCircuit p

theorem programCircuit_eval {r d t : Nat} (B F : Nat)
    (p : SourceProgram (Instance r t) (SourceEncoding.bitLength r d B)) (u : BinaryWord (SourceEncoding.bitLength r d B)) :
    (programCircuit B F p).eval (rawInputs (fun i => bitToBool (u i))) 0 =
      p.eval (verify (d := d) B F) u := by
  cases p with
  | source a h eta => exact sourceCircuit_eval B F a h eta u
  | point target => exact pointCircuit_eval target u

theorem programCircuit_gates_le {r d t : Nat} (B F : Nat)
    (p : SourceProgram (Instance r t) (SourceEncoding.bitLength r d B)) :
    (programCircuit B F p).gates ≤ capacity r d t B := by
  cases p with
  | source a h eta => exact sourceCircuit_gates_le B F a h eta
  | point p =>
    have hp := pointCircuit_gates_le p
    change (pointCircuit p).gates ≤ _
    unfold capacity
    omega

/-- Actual typed NAND syntax, including unused padding gates. -/
def code {r d t : Nat} (B F : Nat)
    (p : SourceProgram (Instance r t) (SourceEncoding.bitLength r d B)) :
    Code (SourceEncoding.bitLength r d B + 2) (capacity r d t B) :=
  let c := programCircuit B F p
  SourceCircuitCompiler.castCode (Nat.add_sub_of_le (programCircuit_gates_le B F p))
    ((Code.ofProgram c.program (c.output 0)).pad (capacity r d t B - c.gates))

/-- The interface cannot receive forged external constant pins. -/
def run {ell gates : Nat} (c : Code (ell + 2) gates) (u : BinaryWord ell) : Bool :=
  c.eval (rawInputs (fun i => bitToBool (u i)))

@[simp] theorem code_run {r d t : Nat} (B F : Nat)
    (p : SourceProgram (Instance r t) (SourceEncoding.bitLength r d B)) :
    run (code B F p) = p.eval (verify (d := d) B F) := by
  funext u
  simp only [run, code, SourceCircuitCompiler.castCode_eval, Code.pad_eval, Code.ofProgram_eval]
  exact programCircuit_eval B F p u

/-- This measures actual gates in the serialized program, rather than a promised size. -/
def size {ell gates : Nat} (c : Code (ell + 2) gates) : Nat := c.program.gates

@[simp] theorem code_size {r d t : Nat} (B F : Nat)
    (p : SourceProgram (Instance r t) (SourceEncoding.bitLength r d B)) :
    size (code B F p) = capacity r d t B := Code.program_gates _

/-- No semantic or padding obligations remain as caller-supplied fields. -/
def compiler {r d t : Nat} (B F : Nat) :
    SourcePaddedCompiler (verify (r := r) (d := d) (t := t) B F)
      (Code (SourceEncoding.bitLength r d B + 2) (capacity r d t B)) (capacity r d t B) where
  compile := code B F
  run := run
  size := size
  correct := code_run B F
  padded := code_size B F

abbrev descriptorLength (r d t B : Nat) :=
  descriptionBits (SourceEncoding.bitLength r d B + 2) (capacity r d t B)

/-- Explicit descriptor bits of both concrete branches. -/
def description {r d t : Nat} (B F : Nat)
    (p : SourceProgram (Instance r t) (SourceEncoding.bitLength r d B)) :
    Fin (descriptorLength r d t B) → Bool := (code B F p).serialize.bits

/-- Public polynomial descriptor count for the actual padded code. -/
theorem descriptorLength_polynomial (r d t B : Nat) :
    descriptorLength r d t B = (2 * capacity r d t B + 1) *
      (SourceEncoding.bitLength r d B + 2 + capacity r d t B) := descriptionBits_polynomial _ _

/-- One fixed universal graph also executes the actual serialized descriptors. -/
theorem description_eval {r d t : Nat} (B F : Nat)
    (p : SourceProgram (Instance r t) (SourceEncoding.bitLength r d B)) (u : BinaryWord (SourceEncoding.bitLength r d B)) :
    (UniversalNand.graph (SourceEncoding.bitLength r d B + 2) (capacity r d t B)).eval
      (description B F p) (rawInputs (fun i => bitToBool (u i))) =
      p.eval (verify (d := d) B F) u := by
  rw [description, graph_serialize_eval]
  exact congrFun (code_run B F p) u

/-- Fully expanded capacity is a polynomial in public dimensions and bit width. -/
theorem capacity_polynomial (r d t B : Nat) :
    capacity r d t B =
      r*d*(40*magnitudeWidth B+7) +
      t*d*(4*((r+1)*(2*magnitudeWidth B+3+19*(2*magnitudeWidth B+r*d+r+2))+1) +
        40*(2*magnitudeWidth B+r*d+r+2)+4) +
      r*d*(21*magnitudeWidth B*(2*magnitudeWidth B+1)+3+
        19*(2*magnitudeWidth B+r*d+r+2)) +
      20*(2*magnitudeWidth B+r*d+r+2)+6 +
      4*((r*d)*(magnitudeWidth B+1)) +
      2*((r*d)*(magnitudeWidth B+1)+1)*(4*((r*d)*(magnitudeWidth B+1))+3)+2 := by
  rw [capacity, SourceCircuit.sourcePad_polynomial]
  rfl

end NuSeal.SourcePaddingCircuit
