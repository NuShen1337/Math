import Theoretical.Source.SourceProgramSerializationSourceTemplate
import Theoretical.Circuits.NandMachineFamilyResourcesSource

set_option backward.isDefEq.respectTransparency false

/-!
# Executed binary-menu expansion for ordinary source descriptors

The menu slot occupies exactly its binary width. An explicit NAND graph copies
the complete matrix, affine tape and mask while computing the one-hot menu by
ordinary equality circuits. Both constant bits are synthesized from an existing
source input; the offset block ensures one exists even for an empty source word.
-/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace NuSeal.SourceProgramSerialization
open NandArithmetic SourceEncoding
open scoped BigOperators

/-- The logarithmic-width binary representation of a menu slot. -/
def compactSourceMenuWidth (n : Nat) : Nat := Nat.clog 2 (n+1)

@[simp] theorem compactSourceMenuWidth_pow (n : Nat) :
    2 ^ compactSourceMenuWidth n = isolationMenuLength n := rfl

/-- Matrix, full affine matrix, full offsets, binary menu slot, then mask. -/
def compactSourceDataLength (r t n : Nat) : Nat :=
  t*r + (isolationMenuLength n*n +
    (isolationMenuLength n + (compactSourceMenuWidth n+n)))

theorem compactSourceDataLength_pos (r t n : Nat) :
    0 < compactSourceDataLength r t n := by
  have h := isolationMenuLength_pos n
  unfold compactSourceDataLength
  omega

def compactSourceDataSeed (r t n : Nat) : Fin (compactSourceDataLength r t n) :=
  ⟨0, compactSourceDataLength_pos r t n⟩

def compactSourceMatrixSlot (r t n : Nat) (i : Fin (t*r)) :
    Fin (compactSourceDataLength r t n) := i.castAdd _

def compactSourceAffineSlot (r t n : Nat) (i : Fin (isolationMenuLength n*n)) :
    Fin (compactSourceDataLength r t n) := (i.castAdd _).natAdd (t*r)

def compactSourceOffsetSlot (r t n : Nat) (i : Fin (isolationMenuLength n)) :
    Fin (compactSourceDataLength r t n) :=
  ((i.castAdd _).natAdd (isolationMenuLength n*n)).natAdd (t*r)

def compactSourceMenuSlot (r t n : Nat) (i : Fin (compactSourceMenuWidth n)) :
    Fin (compactSourceDataLength r t n) :=
  (((i.castAdd n).natAdd (isolationMenuLength n)).natAdd
    (isolationMenuLength n*n)).natAdd (t*r)

def compactSourceMaskSlot (r t n : Nat) (i : Fin n) :
    Fin (compactSourceDataLength r t n) :=
  (((i.natAdd (compactSourceMenuWidth n)).natAdd (isolationMenuLength n)).natAdd
    (isolationMenuLength n*n)).natAdd (t*r)

/-- No preprocessing oracle is used: every field is an ordinary Boolean input. -/
def compactSourceDataBits {r t n : Nat} (a : SourcePaddingCircuit.Instance r t)
    (h : IsolationOutcome n) (eta : BinaryWord n) :
    Fin (compactSourceDataLength r t n) → Bool :=
  Fin.append (fun ji : Fin (t*r) => a (finProdFinEquiv.symm ji).1 (finProdFinEquiv.symm ji).2)
    (Fin.append (fun ji : Fin (isolationMenuLength n*n) =>
      bitToBool (h.2.1 (finProdFinEquiv.symm ji).1 (finProdFinEquiv.symm ji).2))
      (Fin.append (fun j => bitToBool (h.2.2 j))
        (Fin.append (natWord (compactSourceMenuWidth n) h.1.val)
          (fun i => bitToBool (eta i)))))

@[simp] theorem compactSourceDataBits_menu {r t n : Nat}
    (a : SourcePaddingCircuit.Instance r t) (h : IsolationOutcome n) (eta : BinaryWord n) :
    (compactSourceDataBits a h eta) ∘ compactSourceMenuSlot r t n =
      natWord (compactSourceMenuWidth n) h.1.val := by
  funext i
  simp [compactSourceDataBits, compactSourceMenuSlot]

/-- One equality test compares the dynamic menu bits with a fixed public slot. -/
def compactSourceMenuEqCircuit (r t n : Nat) (j : Fin (isolationMenuLength n)) :
    Circuit (compactSourceDataLength r t n+2) 1 :=
  Circuit.checkEQ (KESelectorCircuit.one (compactSourceDataLength r t n))
    (Circuit.select (fun i => (compactSourceMenuSlot r t n i).castAdd 2))
    (Circuit.constWord (KESelectorCircuit.one (compactSourceDataLength r t n))
      (compactSourceMenuWidth n) j.val)

theorem compactSourceMenuEqCircuit_eval (r t n : Nat)
    (j : Fin (isolationMenuLength n)) (x : Fin (compactSourceDataLength r t n) → Bool) :
    (compactSourceMenuEqCircuit r t n j).eval (KESelectorCircuit.pinned x) 0 =
      decide (wordValue (x ∘ compactSourceMenuSlot r t n) = j.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [compactSourceMenuEqCircuit,
    Circuit.eval_checkEQ _ _ _ _ (KESelectorCircuit.pinned_one x),
    Circuit.constWord_value _ _ _ _ (KESelectorCircuit.pinned_one x)]
  · simp [Function.comp_def]
  · exact j.isLt

@[simp] theorem compactSourceMenuEqCircuit_gates (r t n : Nat)
    (j : Fin (isolationMenuLength n)) :
    (compactSourceMenuEqCircuit r t n j).gates = 40*compactSourceMenuWidth n+4 := by
  simp [compactSourceMenuEqCircuit]
  omega

/-- Public output wiring, with the only nontrivial subgraphs at the menu block. -/
def compactSourcePinnedExpansionCircuit (r t n : Nat) :
    Circuit (compactSourceDataLength r t n+2) (sourceDataLength r t n) :=
  (Circuit.select (fun i => (compactSourceMatrixSlot r t n i).castAdd 2)).fanout
    ((Circuit.select (fun i => (compactSourceAffineSlot r t n i).castAdd 2)).fanout
      ((Circuit.select (fun i => (compactSourceOffsetSlot r t n i).castAdd 2)).fanout
        ((Circuit.bundle (compactSourceMenuEqCircuit r t n)).fanout
          (Circuit.select (fun i => (compactSourceMaskSlot r t n i).castAdd 2)))))

/-- The actual fixed ordinary-bit NAND DAG, including all constant synthesis. -/
def compactSourceExpansionCircuit (r t n : Nat) :
    Circuit (compactSourceDataLength r t n) (sourceDataLength r t n) :=
  ((Circuit.select id).fanout (KESelectorCircuit.constants (compactSourceDataSeed r t n))).comp
    (compactSourcePinnedExpansionCircuit r t n)

theorem compactSourcePinnedExpansionCircuit_eval {r t n : Nat}
    (a : SourcePaddingCircuit.Instance r t) (h : IsolationOutcome n) (eta : BinaryWord n) :
    (compactSourcePinnedExpansionCircuit r t n).eval
      (KESelectorCircuit.pinned (compactSourceDataBits a h eta)) = sourceDataBits a h eta := by
  have hm (j : Fin (isolationMenuLength n)) :
      (compactSourceMenuEqCircuit r t n j).eval
        (KESelectorCircuit.pinned (compactSourceDataBits a h eta)) 0 = decide (j = h.1) := by
    rw [compactSourceMenuEqCircuit_eval, compactSourceDataBits_menu,
      wordValue_natWord (compactSourceMenuWidth n) _ h.1.isLt]
    simp [Fin.ext_iff, eq_comm]
  have hb : (Circuit.bundle (compactSourceMenuEqCircuit r t n)).eval
      (KESelectorCircuit.pinned (compactSourceDataBits a h eta)) =
        fun j => decide (j = h.1) := by
    funext j
    rw [Circuit.eval_bundle, hm]
  simp only [compactSourcePinnedExpansionCircuit, Circuit.eval_fanout,
    Circuit.eval_select, hb]
  simp only [Function.comp_def, KESelectorCircuit.pinned_left]
  simp [compactSourceMatrixSlot, compactSourceAffineSlot, compactSourceOffsetSlot,
    compactSourceMaskSlot, compactSourceDataBits, sourceDataBits]

/-- Exact field-for-field expansion from the binary-menu source word. -/
@[simp] theorem compactSourceExpansionCircuit_eval {r t n : Nat}
    (a : SourcePaddingCircuit.Instance r t) (h : IsolationOutcome n) (eta : BinaryWord n) :
    (compactSourceExpansionCircuit r t n).eval (compactSourceDataBits a h eta) =
      sourceDataBits a h eta := by
  simp only [compactSourceExpansionCircuit, Circuit.eval_comp, Circuit.eval_fanout,
    Circuit.eval_select, Function.comp_id, KESelectorCircuit.constants_eval]
  exact compactSourcePinnedExpansionCircuit_eval a h eta

/-- Exact charged cost: one constant pair and one equality circuit per menu slot. -/
@[simp] theorem compactSourceExpansionCircuit_gates (r t n : Nat) :
    (compactSourceExpansionCircuit r t n).gates =
      3 + isolationMenuLength n*(40*compactSourceMenuWidth n+4) := by
  simp [compactSourceExpansionCircuit, compactSourcePinnedExpansionCircuit]

/-- Binary menu width is bounded even at n = 0. -/
theorem compactSourceMenuWidth_le (n : Nat) : compactSourceMenuWidth n ≤ n+1 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  exact Nat.le_of_lt Nat.lt_two_pow_self

/-- Polynomial input length includes all affine-tape and mask bits unchanged. -/
theorem compactSourceDataLength_le (r t n : Nat) :
    compactSourceDataLength r t n ≤ t*r + 2*(n+1)*n + 4*n+3 := by
  have hL := SourcePaddingCircuit.isolationMenuLength_le_linear n
  have hm := Nat.mul_le_mul_right n hL
  have hw := compactSourceMenuWidth_le n
  unfold compactSourceDataLength
  omega

/-- A concrete quadratic NAND bound for binary-to-one-hot expansion. -/
theorem compactSourceExpansionCircuit_gates_le (r t n : Nat) :
    (compactSourceExpansionCircuit r t n).gates ≤ 3 + 2*(n+1)*(40*(n+1)+4) := by
  rw [compactSourceExpansionCircuit_gates]
  exact Nat.add_le_add_left (Nat.mul_le_mul
    (SourcePaddingCircuit.isolationMenuLength_le_linear n)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (compactSourceMenuWidth_le n)) _)) _

open WrapperResources

/-- Generic polynomial descriptor length with no special assumptions on r or t. -/
theorem compactSourceDataLength_polynomiallyBounded (r t n : Nat → Nat)
    (hr : PolynomiallyBounded r) (ht : PolynomiallyBounded t)
    (hn : PolynomiallyBounded n) :
    PolynomiallyBounded (fun N => compactSourceDataLength (r N) (t N) (n N)) := by
  apply polynomiallyBounded_of_le (g := fun N =>
    t N*r N + 2*(n N+1)*n N + 4*n N+3)
  · repeat first
      | assumption
      | exact polynomiallyBounded_const _
      | apply polynomiallyBounded_add
      | apply polynomiallyBounded_mul
  · intro N
    exact compactSourceDataLength_le _ _ _

/-- The executed binary-menu adapter itself has polynomial NAND size. -/
theorem compactSourceExpansionCircuit_polynomiallyBounded (r t n : Nat → Nat)
    (hn : PolynomiallyBounded n) :
    PolynomiallyBounded (fun N =>
      (compactSourceExpansionCircuit (r N) (t N) (n N)).gates) := by
  apply polynomiallyBounded_of_le (g := fun N => 3 + 2*(n N+1)*(40*(n N+1)+4))
  · repeat first
      | assumption
      | exact polynomiallyBounded_const _
      | apply polynomiallyBounded_add
      | apply polynomiallyBounded_mul
  · intro N
    exact compactSourceExpansionCircuit_gates_le _ _ _

/-- Empty source words still have the single original affine offset input. -/
@[simp] theorem compactSourceDataLength_zero (r t : Nat) :
    compactSourceDataLength r t 0 = t*r+1 := by
  simp [compactSourceDataLength, compactSourceMenuWidth, isolationMenuLength, nextPowerOfTwo]

/-- Width zero has one menu candidate, and needs no exceptional semantic branch. -/
@[simp] theorem compactSourceExpansionCircuit_gates_zero (r t : Nat) :
    (compactSourceExpansionCircuit r t 0).gates = 7 := by
  simp [compactSourceMenuWidth, isolationMenuLength, nextPowerOfTwo]

end NuSeal.SourceProgramSerialization
