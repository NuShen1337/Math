import Theoretical.Compiler.CompilerTagCircuitTape
import Theoretical.Circuits.ConcreteFramedVerifierTM2

set_option backward.isDefEq.respectTransparency false

/-!
# Inverse-tag machine bounds in the original raw input length

Every bound in this file is a univariate polynomial in the length of the
original public tape. In particular a zero-column tape does not expose an
uncharged tag-width parameter. These are bounds for the fixed-parameter
compiled machines, not a uniform code-generation algorithm or a complete
computational-security reduction.
-/
namespace NuSeal.CompilerTagCircuit
open Compiler NandArithmetic Turing Computability

/-- Every column contributes its actual sign bit to the original tape. -/
theorem columns_le_publicTapeLength (a b rows columns wordWidth tagWidth : Nat) :
    columns ≤ publicTapeLength a b rows columns wordWidth tagWidth := by
  unfold publicTapeLength
  simp only [Nat.mul_add, Nat.mul_one]
  omega

/-- Every original tag bit is charged in the raw tape length, even at width zero. -/
theorem tagBits_le_publicTapeLength (a b rows columns wordWidth tagWidth : Nat) :
    columns * tagWidth ≤ publicTapeLength a b rows columns wordWidth tagWidth := by
  unfold publicTapeLength
  simp only [Nat.mul_add, Nat.mul_one]
  omega

/-- The full output bundle's public gate budget depends polynomially only on
raw tape length when the tape includes every tag bit and every sign bit. -/
theorem allGateBudget_le_rawPolynomial (m n w : Nat) (hn : n ≤ m) (hw : n * w ≤ m) :
    (n * n) * gateBound n w ≤ 43 * (m + 1) ^ 4 := by
  have hn' : n ≤ m + 1 := by omega
  have hn2 : n ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left hn' 2
  have hg : gateBound n w ≤ 43 * (m + 1) ^ 2 := by
    unfold gateBound
    nlinarith
  calc
    (n * n) * gateBound n w ≤ (m + 1) ^ 2 * (43 * (m + 1) ^ 2) :=
      Nat.mul_le_mul (by simpa only [pow_two] using hn2) hg
    _ = 43 * (m + 1) ^ 4 := by ring

/-- All serialized literal costs have one universal raw-length polynomial. -/
theorem allLiteralBudget_le_rawPolynomial (m n w : Nat) (hn : n ≤ m) (hw : n * w ≤ m) :
    allLiteralBudget m n w ≤ 4000 * (m + 1) ^ 8 := by
  let t := (m + 1) ^ 4
  have ht : 1 ≤ t := by
    have hp : 0 < (m + 1) ^ 4 := by positivity
    exact hp
  have hm : m ≤ t := (by omega : m ≤ m + 1).trans
    (le_self_pow (by omega : 1 ≤ m + 1) (by decide : 4 ≠ 0))
  have ht2 : t ≤ t ^ 2 := le_self_pow ht (by decide : 2 ≠ 0)
  have hg : (n * n) * gateBound n w ≤ 43 * t :=
    allGateBudget_le_rawPolynomial m n w hn hw
  have hn2 : n * n ≤ t := by
    calc
      n * n = n ^ 2 := by ring
      _ ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (m + 1) ^ 4 := pow_le_pow_right' (by omega) (by decide : 2 ≤ 4)
  have hb : 2 * (m + (n * n) * gateBound n w) + 3 ≤ 91 * t := by omega
  have hc : m + (n * n) * gateBound n w + 2 ≤ 46 * t := by omega
  have hprod := Nat.mul_le_mul hg hb
  have hout := Nat.mul_le_mul hn2 hc
  have hsum : allLiteralBudget m n w ≤ 4000 * t ^ 2 := by
    unfold allLiteralBudget
    nlinarith
  simpa only [t, ← pow_mul] using hsum

/-- The framing interpreter's charged input length is polynomial in raw length. -/
theorem allEncodedBudget_le_rawPolynomial (m n w : Nat) (hn : n ≤ m) (hw : n * w ≤ m) :
    m + allLiteralBudget m n w ≤ 4001 * (m + 1) ^ 8 := by
  have hm : m ≤ (m + 1) ^ 8 := (by omega : m ≤ m + 1).trans
    (le_self_pow (by omega : 1 ≤ m + 1) (by decide : 8 ≠ 0))
  have hL := allLiteralBudget_le_rawPolynomial m n w hn hw
  omega

/-- A common polynomial for the actual machine clock, with no public parameter
hidden in its coefficients. -/
theorem allClockBudget_le_rawPolynomial (m n w : Nat) (hn : n ≤ m) (hw : n * w ≤ m) :
    24 * (m + allLiteralBudget m n w) ^ 2 ≤ 400000000 * (m + 1) ^ 16 := by
  have hb := allEncodedBudget_le_rawPolynomial m n w hn hw
  calc
    24 * (m + allLiteralBudget m n w) ^ 2 ≤ 24 * (4001 * (m + 1) ^ 8) ^ 2 :=
      Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left hb 2)
    _ = 384192024 * (m + 1) ^ 16 := by ring
    _ ≤ 400000000 * (m + 1) ^ 16 := Nat.mul_le_mul_right _ (by decide)

/-- A common polynomial for every serialized finite-control row and callback. -/
theorem allControlBudget_le_rawPolynomial (m n w : Nat) (hn : n ≤ m) (hw : n * w ≤ m) :
    433 * (allLiteralBudget m n w + 30) ^ 2 ≤ 8000000000 * (m + 1) ^ 16 := by
  have h1 : 1 ≤ (m + 1) ^ 8 := by
    have hp : 0 < (m + 1) ^ 8 := by positivity
    exact hp
  have hL := allLiteralBudget_le_rawPolynomial m n w hn hw
  have hb : allLiteralBudget m n w + 30 ≤ 4030 * (m + 1) ^ 8 := by omega
  calc
    433 * (allLiteralBudget m n w + 30) ^ 2 ≤ 433 * (4030 * (m + 1) ^ 8) ^ 2 :=
      Nat.mul_le_mul_left 433 (Nat.pow_le_pow_left hb 2)
    _ = 7032309700 * (m + 1) ^ 16 := by ring
    _ ≤ 8000000000 * (m + 1) ^ 16 := Nat.mul_le_mul_right _ (by decide)

/-- All inverse-tag graph gates are charged to the original public tape. -/
theorem tapeRanksCircuit_gates_le_raw (a b rows columns wordWidth tagWidth : Nat) :
    (tapeRanksCircuit a b rows columns wordWidth tagWidth).gates ≤
      43 * (publicTapeLength a b rows columns wordWidth tagWidth + 1) ^ 4 := by
  exact (ranksCircuit_gates_le _ _).trans (allGateBudget_le_rawPolynomial _ _ _
    (columns_le_publicTapeLength _ _ _ _ _ _) (tagBits_le_publicTapeLength _ _ _ _ _ _))

/-- Literal bits of the original-tape inverse machine, with a raw-length bound. -/
theorem tapeRanksCircuit_literalSize_le_raw (a b rows columns wordWidth tagWidth : Nat) :
    NandTM2Framing.literalSize (tapeRanksCircuit a b rows columns wordWidth tagWidth) ≤
      4000 * (publicTapeLength a b rows columns wordWidth tagWidth + 1) ^ 8 := by
  exact (ranksCircuit_literalSize_le _ _).trans (allLiteralBudget_le_rawPolynomial _ _ _
    (columns_le_publicTapeLength _ _ _ _ _ _) (tagBits_le_publicTapeLength _ _ _ _ _ _))

/-- Every actual finite callback table is included in this control-size bound. -/
theorem tapeRanksCircuit_controlSize_le_raw (a b rows columns wordWidth tagWidth : Nat) :
    (NandTM2Framing.controlDescription
      (NandTM2Framing.header (publicTapeLength a b rows columns wordWidth tagWidth))
      (NandTM2Framing.suffix (tapeRanksCircuit a b rows columns wordWidth tagWidth))).length ≤
        8000000000 * (publicTapeLength a b rows columns wordWidth tagWidth + 1) ^ 16 := by
  exact (ranksCircuit_controlSize_le _ _).trans (allControlBudget_le_rawPolynomial _ _ _
    (columns_le_publicTapeLength _ _ _ _ _ _) (tagBits_le_publicTapeLength _ _ _ _ _ _))

/-- The serialized start-label name and complete control table together fit
the same raw-length polynomial; every finite callback truth table is charged. -/
theorem tapeRanksCircuit_fullControlSize_le_raw (a b rows columns wordWidth tagWidth : Nat) :
    (ConcreteFramedVerifierTM2.controlBits
      (tapeRanksCircuit a b rows columns wordWidth tagWidth)).length ≤
        8000000000 * (publicTapeLength a b rows columns wordWidth tagWidth + 1) ^ 16 := by
  let m := publicTapeLength a b rows columns wordWidth tagWidth
  let c := tapeRanksCircuit a b rows columns wordWidth tagWidth
  have h1 : 1 ≤ (m + 1) ^ 8 := by
    have hp : 0 < (m + 1) ^ 8 := by positivity
    exact hp
  have hL : NandTM2Framing.literalSize c ≤ 4000 * (m + 1) ^ 8 :=
    tapeRanksCircuit_literalSize_le_raw a b rows columns wordWidth tagWidth
  have hb : NandTM2Framing.literalSize c + 30 ≤ 4030 * (m + 1) ^ 8 := by omega
  calc
    (ConcreteFramedVerifierTM2.controlBits c).length ≤
        434 * (NandTM2Framing.literalSize c + 30) ^ 2 :=
      ConcreteFramedVerifierTM2.controlBits_bound c
    _ ≤ 434 * (4030 * (m + 1) ^ 8) ^ 2 :=
      Nat.mul_le_mul_left 434 (Nat.pow_le_pow_left hb 2)
    _ = 7048550600 * (m + 1) ^ 16 := by ring
    _ ≤ 8000000000 * (m + 1) ^ 16 := Nat.mul_le_mul_right _ (by decide)

/-- Actual framing and interpreter transitions, uniformly bounded in raw length. -/
theorem tapeRanksCircuit_clock_le_raw (a b rows columns wordWidth tagWidth : Nat) :
    NandTM2Framing.totalClock (tapeRanksCircuit a b rows columns wordWidth tagWidth) ≤
      400000000 * (publicTapeLength a b rows columns wordWidth tagWidth + 1) ^ 16 := by
  exact (ranksCircuit_clock_le _ _).trans (allClockBudget_le_rawPolynomial _ _ _
    (columns_le_publicTapeLength _ _ _ _ _ _) (tagBits_le_publicTapeLength _ _ _ _ _ _))

/-- The real Boolean machine returns the full inverse permutation on the
original ordinary input tape within a single raw-length polynomial. -/
def tapeAllInverseOutputsInRawTime (a b rows columns wordWidth tagWidth : Nat)
    (x : Fin (publicTapeLength a b rows columns wordWidth tagWidth) → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine
      (tapeRanksCircuit a b rows columns wordWidth tagWidth))
      (List.ofFn x) (some (List.ofFn (tapeAllInverseBits a b rows columns wordWidth tagWidth x)))
      (400000000 * (publicTapeLength a b rows columns wordWidth tagWidth + 1) ^ 16) where
  steps := NandTM2Framing.totalClock (tapeRanksCircuit a b rows columns wordWidth tagWidth)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, tapeRanksCircuit_eval] using
      (NandTM2Framing.outputsInExactTime (tapeRanksCircuit a b rows columns wordWidth tagWidth) x).evals_in_steps
  steps_le_m := tapeRanksCircuit_clock_le_raw a b rows columns wordWidth tagWidth

/-- Fixed-public-parameter mathlib certificates all use the same polynomial.
This does not assert that the family of machines is uniformly generated. -/
noncomputable def tapeAllInverseComputableInRawPolyTime (a b rows columns wordWidth tagWidth : Nat) :
    TM2ComputableInPolyTime
      (NandTM2.vectorEncoding (publicTapeLength a b rows columns wordWidth tagWidth)).encode
      (NandTM2.vectorEncoding (columns * columns)).encode
      (tapeAllInverseBits a b rows columns wordWidth tagWidth) where
  tm := NandTM2Framing.circuitMachine (tapeRanksCircuit a b rows columns wordWidth tagWidth)
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 400000000 * (Polynomial.X + 1) ^ 16
  outputsFun x := by
    change TM2OutputsInTime (NandTM2Framing.circuitMachine
      (tapeRanksCircuit a b rows columns wordWidth tagWidth)) (List.map id (List.ofFn x))
      (some (List.map id (List.ofFn (tapeAllInverseBits a b rows columns wordWidth tagWidth x)))) _
    simpa [NandTM2.vectorEncoding] using
      tapeAllInverseOutputsInRawTime a b rows columns wordWidth tagWidth x

/-- A univariate raw-length envelope for the complete inverse-tag circuit,
its serialized literals and callback tables, and its real machine transitions. -/
theorem tapeRanksCircuit_raw_resources (a b rows columns wordWidth tagWidth : Nat) :
    let c := tapeRanksCircuit a b rows columns wordWidth tagWidth
    let m := publicTapeLength a b rows columns wordWidth tagWidth
    c.gates ≤ 43 * (m + 1) ^ 4 ∧
      NandTM2Framing.literalSize c ≤ 4000 * (m + 1) ^ 8 ∧
      (NandTM2Framing.controlDescription (NandTM2Framing.header m)
        (NandTM2Framing.suffix c)).length ≤ 8000000000 * (m + 1) ^ 16 ∧
      (ConcreteFramedVerifierTM2.controlBits c).length ≤ 8000000000 * (m + 1) ^ 16 ∧
      NandTM2Framing.totalClock c ≤ 400000000 * (m + 1) ^ 16 := by
  exact ⟨tapeRanksCircuit_gates_le_raw _ _ _ _ _ _,
    tapeRanksCircuit_literalSize_le_raw _ _ _ _ _ _,
    tapeRanksCircuit_controlSize_le_raw _ _ _ _ _ _,
    tapeRanksCircuit_fullControlSize_le_raw _ _ _ _ _ _,
    tapeRanksCircuit_clock_le_raw _ _ _ _ _ _⟩

end NuSeal.CompilerTagCircuit
