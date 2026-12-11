import Theoretical.Compiler.CompilerCompCircuitAssembleOriginal
import Theoretical.Primitives.KEStatementEncodingPadded

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Actual gate-free KE statement repacking and padding

The input contains already computed scalar words plus two synthesized constants.
The output has all five required header fields, original row-major matrix order,
all target entries, exact field widths, and every padded zero. Only wire
selection is needed; no preformatted statement is supplied as ordinary input.
-/
noncomputable section
namespace NuSeal.CompilerCompStatementFormat
open NandArithmetic KEStatementEncoding KEWitnessEncoding

/-- Source order is each scalar row's matrix entries followed by its target. -/
def sourceLength (p : Layout) (r : Nat) : Nat := (p.rows*(p.coefficients+1))*r

def sourceValues (p : Layout) (ξ : Statement p.rows p.coefficients)
    (i : Fin p.rows) : Fin (p.coefficients+1) → Nat :=
  Fin.lastCases (residue p.q (ξ.target i)) (fun j => residue p.q (ξ.matrix i j))

def sourceBits (p : Layout) (r : Nat) (ξ : Statement p.rows p.coefficients) :
    Fin (sourceLength p r) → Bool :=
  fun out =>
    let fb : Fin (p.rows*(p.coefficients+1)) × Fin r := finProdFinEquiv.symm out
    let ij : Fin p.rows × Fin (p.coefficients+1) := finProdFinEquiv.symm fb.1
    encodeNat r (sourceValues p ξ ij.1 ij.2) fb.2

def packedInput {p : Layout} {r : Nat} (bits : Fin (sourceLength p r) → Bool) :
    Fin (2+sourceLength p r) → Bool := Fin.append (fun i : Fin 2 => i.val == 1) bits

def zero (p : Layout) (r : Nat) : Fin (2+sourceLength p r) := (0 : Fin 2).castAdd _
def one (p : Layout) (r : Nat) : Fin (2+sourceLength p r) := (1 : Fin 2).castAdd _

@[simp] theorem packedInput_zero {p : Layout} {r : Nat} (bits : Fin (sourceLength p r) → Bool) :
    packedInput bits (zero p r) = false := by simp [packedInput, zero]
@[simp] theorem packedInput_one {p : Layout} {r : Nat} (bits : Fin (sourceLength p r) → Bool) :
    packedInput bits (one p r) = true := by simp [packedInput, one]
@[simp] theorem packedInput_bit {p : Layout} {r : Nat} (bits : Fin (sourceLength p r) → Bool)
    (j : Fin (sourceLength p r)) : packedInput bits (j.natAdd 2) = bits j := by
  simp only [packedInput, Fin.append_right]

/-- Truncation/zero-extension selects the same numerical bit at every new width. -/
theorem resize_encodeNat {r w : Nat} (v : Nat) (hv : v < 2^r) (b : Fin w) :
    (if h : b.val < r then encodeNat r v ⟨b.val,h⟩ else false) = encodeNat w v b := by
  by_cases hb : b.val < r
  · simp only [encodeNat, BitVec.getLsbD_ofNat, hb, b.isLt,
      decide_true, Bool.true_and]
    simp
  · have hvb : v < 2^b.val := hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [dite_eq_right hb, encodeNat, BitVec.getLsbD_ofNat, b.isLt,
      decide_true, Bool.true_and, Nat.testBit_eq_false_of_lt hvb]

/-- One scalar field bit, resized only by wires and the synthesized zero. -/
def wordWire (p : Layout) (r : Nat) (i : Fin p.rows) (j : Fin (p.coefficients+1))
    (b : Fin (fieldWidth p)) : Fin (2+sourceLength p r) :=
  if h : b.val < r then (finProdFinEquiv (finProdFinEquiv (i,j), ⟨b.val,h⟩)).natAdd 2 else zero p r

theorem wordWire_eval (p : Layout) (r : Nat) (ξ : Statement p.rows p.coefficients)
    (hv : ∀ i j, sourceValues p ξ i j < 2^r) (i : Fin p.rows) (j : Fin (p.coefficients+1))
    (b : Fin (fieldWidth p)) :
    packedInput (sourceBits p r ξ) (wordWire p r i j b) = encodeNat (fieldWidth p) (sourceValues p ξ i j) b := by
  unfold wordWire
  split_ifs with h
  · rw [packedInput_bit]
    simp only [sourceBits, Equiv.symm_apply_apply]
    simpa only [dite_eq_left h] using resize_encodeNat (sourceValues p ξ i j) (hv i j) b
  · rw [packedInput_zero]
    simpa only [dite_eq_right h] using resize_encodeNat (sourceValues p ξ i j) (hv i j) b

/-- Static mapping from full raw statement bit positions into the computed words. -/
def rawWire (p : Layout) (r : Nat) (out : Fin (rawLength p)) : Fin (2+sourceLength p r) :=
  let fb : Fin (fieldCount p) × Fin (fieldWidth p) := finProdFinEquiv.symm out
  Fin.addCases
    (fun h : Fin 5 => if encodeNat (fieldWidth p) (expectedHeader p h) fb.2 then one p r else zero p r)
    (Fin.addCases
      (fun c : Fin (p.rows*p.coefficients) =>
        let ij : Fin p.rows × Fin p.coefficients := finProdFinEquiv.symm c
        wordWire p r ij.1 ij.2.castSucc fb.2)
      (fun i : Fin p.rows => wordWire p r i (Fin.last p.coefficients) fb.2)) fb.1

theorem rawWire_eval (p : Layout) (r : Nat) (ξ : Statement p.rows p.coefficients)
    (hv : ∀ i j, sourceValues p ξ i j < 2^r) (out : Fin (rawLength p)) :
    packedInput (sourceBits p r ξ) (rawWire p r out) = encodeRaw p ξ out := by
  obtain ⟨⟨f,b⟩,rfl⟩ := finProdFinEquiv.surjective out
  simp only [rawWire, encodeRaw, packFields, Equiv.symm_apply_apply]
  refine Fin.addCases (fun h => ?_) (fun c => ?_) f
  · simp only [Fin.addCases_left, encodedFields]
    cases hh : encodeNat (fieldWidth p) (expectedHeader p h) b <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, packedInput_zero, packedInput_one]
  · refine Fin.addCases (fun e => ?_) (fun i => ?_) c
    · simp only [Fin.addCases_right, Fin.addCases_left, encodedFields]
      rw [wordWire_eval p r ξ hv]
      simp only [sourceValues, Fin.lastCases_castSucc]
    · simp only [Fin.addCases_right, encodedFields]
      rw [wordWire_eval p r ξ hv]
      simp only [sourceValues, Fin.lastCases_last]

/-- Padding is an explicit zero wire at every index beyond the raw layout. -/
def outputWire (p : Layout) (r κ : Nat) (out : Fin κ) : Fin (2+sourceLength p r) :=
  if h : out.val < rawLength p then rawWire p r ⟨out.val,h⟩ else zero p r

def circuit (p : Layout) (r κ : Nat) : Circuit (2+sourceLength p r) κ :=
  Circuit.select (outputWire p r κ)

@[simp] theorem circuit_gates (p : Layout) (r κ : Nat) : (circuit p r κ).gates = 0 := rfl

/-- Exact headers, all fields, resized words and zero padding, including every bit. -/
theorem circuit_eval (p : Layout) (r κ : Nat) (ξ : Statement p.rows p.coefficients)
    (hv : ∀ i j, sourceValues p ξ i j < 2^r) :
    (circuit p r κ).eval (packedInput (sourceBits p r ξ)) = KEStatementEncoding.encode p κ ξ := by
  funext out
  simp only [circuit, Circuit.eval_select, Function.comp_def, outputWire, KEStatementEncoding.encode, padRaw]
  split_ifs with h
  · exact rawWire_eval p r ξ hv _
  · exact packedInput_zero _

theorem sourceValues_lt (p : Layout) (r : Nat) (ξ : Statement p.rows p.coefficients)
    (hq : 0 < p.q) (hfit : p.q ≤ 2^r) (i : Fin p.rows) (j : Fin (p.coefficients+1)) :
    sourceValues p ξ i j < 2^r := by
  refine Fin.lastCases ?_ (fun col => ?_) j
  · simpa only [sourceValues, Fin.lastCases_last] using (residue_lt hq (ξ.target i)).trans_le hfit
  · simpa only [sourceValues, Fin.lastCases_castSucc] using (residue_lt hq (ξ.matrix i col)).trans_le hfit

end NuSeal.CompilerCompStatementFormat
