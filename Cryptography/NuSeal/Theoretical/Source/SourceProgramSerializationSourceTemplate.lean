import Theoretical.Source.SourceProgramSerializationTemplate

set_option backward.isDefEq.respectTransparency false

/-!
# Exact source-program templates with ordinary dynamic data

Source matrix and mask bits choose local pieces of the original graph. Affine
coefficient and offset bits choose literal selector wires. Only the linear
isolation menu is enumerated; neither source matrices nor words are enumerated.
-/
set_option maxHeartbeats 2000000
namespace NuSeal.SourceProgramSerialization
open NandArithmetic SourceEncoding
open scoped BigOperators

/-- Public locations of every dynamic source field; menu tests are fixed graphs. -/
structure SourceInputs (data r t n : Nat) where
  matrix : Fin t → Fin r → Fin data
  affine : Fin (isolationMenuLength n) → Fin n → Fin data
  offset : Fin (isolationMenuLength n) → Fin data
  menu : Fin (isolationMenuLength n) → Circuit data 1
  mask : Fin n → Fin data

namespace SourceInputs

def matrixData {data r t n : Nat} (s : SourceInputs data r t n) (x : Fin data → Bool) :
    SourcePaddingCircuit.Instance r t := fun j i => x (s.matrix j i)

def tape {data r t n : Nat} (s : SourceInputs data r t n) (x : Fin data → Bool) :
    AffineHashTape n (isolationMenuLength n) :=
  (fun j i => boolToBit (x (s.affine j i)), fun j => boolToBit (x (s.offset j)))

def maskWord {data r t n : Nat} (s : SourceInputs data r t n) (x : Fin data → Bool) :
    BinaryWord n := fun i => boolToBit (x (s.mask i))

end SourceInputs

/-- The two branches are the original selected term and the original zero word. -/
def sourceRowTermTemplate {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) (j : Fin t) (k : Fin d)
    (negative : Bool) (i : Fin r) :
    Template data (SourceCircuit.inputs r d B) (SourceCircuit.workWidth r d B) :=
  Template.bit (bits j i)
    (.fixed (Circuit.zeroExtend (SourceCircuit.one r d B)
      (Circuit.mask (SourceCircuit.magnitudeCircuit B i k)
        (if negative then SourceCircuit.signCircuit B i k
          else (SourceCircuit.signCircuit B i k).comp Circuit.not))
      (SourceCircuit.workWidth r d B) (SourceCircuit.magnitudeWidth_le_workWidth r d B)))
    (.fixed (Circuit.constWord (SourceCircuit.one r d B) (SourceCircuit.workWidth r d B) 0))

@[simp] theorem eval_sourceRowTermTemplate {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) (x : Fin data → Bool)
    (j : Fin t) (k : Fin d) (negative : Bool) (i : Fin r) :
    (sourceRowTermTemplate B bits j k negative i).evalTemplate x =
      SourceCircuit.rowTerm B (SourcePaddingCircuit.matrix (fun j i => x (bits j i)))
        j k negative i := by
  cases hx : x (bits j i) <;>
    simp [sourceRowTermTemplate, Template.evalTemplate, SourceCircuit.rowTerm,
      SourcePaddingCircuit.matrix, hx]

def sourceRowSummandsTemplate {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) (j : Fin t) (k : Fin d) (negative : Bool) :
    Fin (r+1) → Template data (SourceCircuit.inputs r d B) (SourceCircuit.workWidth r d B) :=
  Fin.lastCases
    (.fixed (Circuit.constWord (SourceCircuit.one r d B) (SourceCircuit.workWidth r d B)
      (if negative && decide (k.val = 0) then 1 else 0)))
    (sourceRowTermTemplate B bits j k negative)

@[simp] theorem eval_sourceRowSummandsTemplate {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) (x : Fin data → Bool)
    (j : Fin t) (k : Fin d) (negative : Bool) (i : Fin (r+1)) :
    (sourceRowSummandsTemplate B bits j k negative i).evalTemplate x =
      SourceCircuit.rowSummands B (SourcePaddingCircuit.matrix (fun j i => x (bits j i)))
        j k negative i := by
  refine Fin.lastCases ?_ (fun i => ?_) i <;>
    simp [sourceRowSummandsTemplate, SourceCircuit.rowSummands, Template.evalTemplate]

def sourceRowSumTemplate {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) (j : Fin t) (k : Fin d) (negative : Bool) :
    Template data (SourceCircuit.inputs r d B) (SourceCircuit.workWidth r d B) :=
  Template.sumWords (SourceCircuit.one r d B) (sourceRowSummandsTemplate B bits j k negative)

@[simp] theorem eval_sourceRowSumTemplate {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) (x : Fin data → Bool)
    (j : Fin t) (k : Fin d) (negative : Bool) :
    (sourceRowSumTemplate B bits j k negative).evalTemplate x =
      SourceCircuit.rowSumCircuit B (SourcePaddingCircuit.matrix (fun j i => x (bits j i)))
        j k negative := by
  simp [sourceRowSumTemplate, SourceCircuit.rowSumCircuit]

def sourceRowTemplate {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) (j : Fin t) (k : Fin d) :
    Template data (SourceCircuit.inputs r d B) 1 :=
  Template.checkEQ (SourceCircuit.one r d B)
    (sourceRowSumTemplate B bits j k false) (sourceRowSumTemplate B bits j k true)

@[simp] theorem eval_sourceRowTemplate {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) (x : Fin data → Bool) (j : Fin t) (k : Fin d) :
    (sourceRowTemplate B bits j k).evalTemplate x =
      SourceCircuit.rowCircuit B (SourcePaddingCircuit.matrix (fun j i => x (bits j i))) j k := by
  simp [sourceRowTemplate, SourceCircuit.rowCircuit]

def sourceRowsTemplate {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) : Template data (SourceCircuit.inputs r d B) 1 :=
  Template.all (SourceCircuit.one r d B) (fun jk : Fin (t*d) =>
    sourceRowTemplate B bits (finProdFinEquiv.symm jk).1 (finProdFinEquiv.symm jk).2)

@[simp] theorem eval_sourceRowsTemplate {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) (x : Fin data → Bool) :
    (sourceRowsTemplate (d := d) B bits).evalTemplate x =
      SourceCircuit.rowsCircuit B (SourcePaddingCircuit.matrix (fun j i => x (bits j i))) := by
  simp [sourceRowsTemplate, SourceCircuit.rowsCircuit]

/-- The canonicality and norm graphs depend only on public parameters. -/
def sourceCoreTemplate {data r d t : Nat} (B F : Nat)
    (bits : Fin t → Fin r → Fin data) : Template data (SourceCircuit.inputs r d B) 1 :=
  ((Template.fixed (SourceCircuit.canonicalCircuit (r := r) (d := d) B)).fanout
    (((sourceRowsTemplate B bits).fanout (.fixed (SourceCircuit.normCircuit B F))).comp
      (.fixed Circuit.and))).comp (.fixed Circuit.and)

@[simp] theorem eval_sourceCoreTemplate {data r d t : Nat} (B F : Nat)
    (bits : Fin t → Fin r → Fin data) (x : Fin data → Bool) :
    (sourceCoreTemplate (d := d) B F bits).evalTemplate x =
      SourceCircuit.circuit B F (SourcePaddingCircuit.matrix (fun j i => x (bits j i))) := by
  simp [sourceCoreTemplate, Template.evalTemplate, SourceCircuit.circuit]

/-- Dynamic masks preserve the original zero-or-one NAND count at each bit. -/
def sourceMaskBitTemplate {data n : Nat} (bits : Fin n → Fin data) (i : Fin n) :
    Template data (n+2) 1 :=
  Template.bit (bits i) (.fixed (Circuit.not.relabel (fun _ => i.castAdd 2)))
    (.fixed (Circuit.select (fun _ => i.castAdd 2)))

@[simp] theorem eval_sourceMaskBitTemplate {data n : Nat} (bits : Fin n → Fin data)
    (x : Fin data → Bool) (i : Fin n) :
    (sourceMaskBitTemplate bits i).evalTemplate x =
      SourcePaddingCircuit.maskBit (fun i => boolToBit (x (bits i))) i := by
  cases hx : x (bits i) <;> simp [sourceMaskBitTemplate, Template.evalTemplate,
    SourcePaddingCircuit.maskBit, hx]

def sourceMaskTemplate {data n : Nat} (bits : Fin n → Fin data) : Template data (n+2) (n+2) :=
  (Template.bundle (sourceMaskBitTemplate bits)).fanout
    (.fixed (Circuit.select (fun i : Fin 2 => i.natAdd n)))

@[simp] theorem eval_sourceMaskTemplate {data n : Nat} (bits : Fin n → Fin data)
    (x : Fin data → Bool) :
    (sourceMaskTemplate bits).evalTemplate x =
      SourcePaddingCircuit.maskCircuit (fun i => boolToBit (x (bits i))) := by
  simp [sourceMaskTemplate, Template.evalTemplate, SourcePaddingCircuit.maskCircuit]

/-- Affine coefficients alter the selected wire, never the number of parity gates. -/
def sourceAffineTermTemplate {data n : Nat} (bits : Fin n → Fin data) (i : Fin n) :
    Template data (n+2) 1 :=
  Template.bit (bits i) (.fixed (Circuit.select (fun _ => i.castAdd 2)))
    (.fixed (Circuit.select (fun _ => SourcePaddingCircuit.zero n)))

@[simp] theorem eval_sourceAffineTermTemplate {data n : Nat} (bits : Fin n → Fin data)
    (x : Fin data → Bool) (i : Fin n) :
    (sourceAffineTermTemplate bits i).evalTemplate x =
      SourcePaddingCircuit.rowTerm (fun i => boolToBit (x (bits i))) i := by
  cases hx : x (bits i) <;> simp [sourceAffineTermTemplate, Template.evalTemplate,
    SourcePaddingCircuit.rowTerm, hx]

def sourceAffineSeedTemplate {data n : Nat} (bit : Fin data) : Template data (n+2) 1 :=
  Template.bit bit (.fixed (Circuit.select (fun _ => SourcePaddingCircuit.one n)))
    (.fixed (Circuit.select (fun _ => SourcePaddingCircuit.zero n)))

@[simp] theorem eval_sourceAffineSeedTemplate {data n : Nat} (bit : Fin data)
    (x : Fin data → Bool) :
    (sourceAffineSeedTemplate (n := n) bit).evalTemplate x =
      Circuit.select (fun _ => SourcePaddingCircuit.rowSeed (boolToBit (x bit))) := by
  cases hx : x bit <;> simp [sourceAffineSeedTemplate, Template.evalTemplate,
    SourcePaddingCircuit.rowSeed, hx]

def sourceAffineRowTemplate {data n : Nat} (bits : Fin n → Fin data) (offset : Fin data) :
    Template data (n+2) 1 :=
  (Template.parity (sourceAffineSeedTemplate offset) (sourceAffineTermTemplate bits)).comp
    (.fixed Circuit.not)

@[simp] theorem eval_sourceAffineRowTemplate {data n : Nat} (bits : Fin n → Fin data)
    (offset : Fin data) (x : Fin data → Bool) :
    (sourceAffineRowTemplate bits offset).evalTemplate x =
      SourcePaddingCircuit.rowZeroCircuit (fun i => boolToBit (x (bits i)))
        (boolToBit (x offset)) := by
  simp only [sourceAffineRowTemplate, Template.evalTemplate, SourcePaddingCircuit.rowZeroCircuit]
  rw [Template.evalTemplate_parity x _ _ (eval_sourceAffineSeedTemplate offset x)]
  simp only [eval_sourceAffineTermTemplate]

/-- One public menu candidate uses precisely its original affine prefix. -/
def sourceHashPrefixTemplate {data r t n : Nat} (s : SourceInputs data r t n)
    (slot : Fin (isolationMenuLength n)) : Template data (n+2) 1 :=
  Template.all (SourcePaddingCircuit.one n) (fun j : Fin (isolationMenuIndex slot) =>
    sourceAffineRowTemplate (s.affine (Fin.castLE (isolationMenuIndex_le slot) j))
      (s.offset (Fin.castLE (isolationMenuIndex_le slot) j)))

@[simp] theorem eval_sourceHashPrefixTemplate {data r t n : Nat} (s : SourceInputs data r t n)
    (slot : Fin (isolationMenuLength n)) (x : Fin data → Bool) :
    (sourceHashPrefixTemplate s slot).evalTemplate x =
      SourcePaddingCircuit.hashCircuit (slot, s.tape x) := by
  simp [sourceHashPrefixTemplate, SourcePaddingCircuit.hashCircuit, SourceInputs.tape]

/-- The only enumerated alternatives are the O(n) public menu slots. -/
def sourceHashTemplate {data r t n : Nat} (s : SourceInputs data r t n) :
    Template data (n+2) 1 :=
  Template.casesByIndex (.fixed (Circuit.select (fun _ => SourcePaddingCircuit.one n)))
    s.menu (sourceHashPrefixTemplate s)

theorem eval_sourceHashTemplate {data r t n : Nat} (s : SourceInputs data r t n)
    (slot : Fin (isolationMenuLength n)) (x : Fin data → Bool)
    (hslot : ∀ i, (s.menu i).eval x 0 = decide (i = slot)) :
    (sourceHashTemplate s).evalTemplate x =
      SourcePaddingCircuit.hashCircuit (slot, s.tape x) := by
  rw [sourceHashTemplate, Template.evalTemplate_casesByIndex x _ _ _ slot hslot]
  exact eval_sourceHashPrefixTemplate s slot x

/-- Template for the literal original masked source circuit. -/
def sourceTemplate {data r d t : Nat} (B F : Nat)
    (s : SourceInputs data r t (SourceEncoding.bitLength r d B)) :
    Template data (SourceEncoding.bitLength r d B + 2) 1 :=
  (sourceMaskTemplate s.mask).comp
    (((sourceCoreTemplate B F s.matrix).fanout (sourceHashTemplate s)).comp (.fixed Circuit.and))

/-- Equality is of circuit structures, including chronological gates and outputs. -/
theorem eval_sourceTemplate {data r d t : Nat} (B F : Nat)
    (s : SourceInputs data r t (SourceEncoding.bitLength r d B))
    (slot : Fin (isolationMenuLength (SourceEncoding.bitLength r d B)))
    (x : Fin data → Bool)
    (hslot : ∀ i, (s.menu i).eval x 0 = decide (i = slot)) :
    (sourceTemplate B F s).evalTemplate x =
      SourcePaddingCircuit.sourceCircuit B F (s.matrixData x) (slot, s.tape x) (s.maskWord x) := by
  simp only [sourceTemplate, Template.evalTemplate, eval_sourceMaskTemplate,
    eval_sourceCoreTemplate, eval_sourceHashTemplate s slot x hslot,
    SourcePaddingCircuit.sourceCircuit]
  rfl

/-- Flat ordinary-bit input: matrix, full affine matrix, offsets, one-hot menu,
then mask. The one-hot menu has only the original linear number of slots. -/
def sourceDataLength (r t n : Nat) : Nat :=
  t*r + (isolationMenuLength n * n +
    (isolationMenuLength n + (isolationMenuLength n + n)))

theorem sourceDataLength_pos (r t n : Nat) : 0 < sourceDataLength r t n := by
  have h := isolationMenuLength_pos n
  unfold sourceDataLength
  omega

/-- A descriptor always supplies a usable seed wire, even for the empty source word. -/
def sourceDataSeed (r t n : Nat) : Fin (sourceDataLength r t n) :=
  ⟨0, sourceDataLength_pos r t n⟩

/-- Public wire locations in the flat source descriptor. -/
def sourceDataInputs (r t n : Nat) : SourceInputs (sourceDataLength r t n) r t n where
  matrix j i := (finProdFinEquiv (j, i)).castAdd _
  affine j i := ((finProdFinEquiv (j, i)).castAdd _).natAdd (t*r)
  offset j := ((j.castAdd _).natAdd (isolationMenuLength n * n)).natAdd (t*r)
  menu j := Circuit.select (fun _ =>
    (((j.castAdd n).natAdd (isolationMenuLength n)).natAdd
      (isolationMenuLength n * n)).natAdd (t*r))
  mask i := (((i.natAdd (isolationMenuLength n)).natAdd (isolationMenuLength n)).natAdd
    (isolationMenuLength n * n)).natAdd (t*r)

/-- Every source datum remains an ordinary input bit of one public-width word. -/
def sourceDataBits {r t n : Nat} (a : SourcePaddingCircuit.Instance r t)
    (h : IsolationOutcome n) (eta : BinaryWord n) : Fin (sourceDataLength r t n) → Bool :=
  Fin.append (fun ji : Fin (t*r) => a (finProdFinEquiv.symm ji).1 (finProdFinEquiv.symm ji).2)
    (Fin.append (fun ji : Fin (isolationMenuLength n * n) =>
      bitToBool (h.2.1 (finProdFinEquiv.symm ji).1 (finProdFinEquiv.symm ji).2))
      (Fin.append (fun j => bitToBool (h.2.2 j))
        (Fin.append (fun j => decide (j = h.1)) (fun i => bitToBool (eta i)))))

@[simp] theorem sourceDataInputs_matrixData {r t n : Nat}
    (a : SourcePaddingCircuit.Instance r t) (h : IsolationOutcome n) (eta : BinaryWord n) :
    (sourceDataInputs r t n).matrixData (sourceDataBits a h eta) = a := by
  funext j i
  simp [SourceInputs.matrixData, sourceDataInputs, sourceDataBits]
  change a (finProdFinEquiv.symm (finProdFinEquiv (j, i))).1
    (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2 = a j i
  rw [Equiv.symm_apply_apply]

@[simp] theorem sourceDataInputs_tape {r t n : Nat}
    (a : SourcePaddingCircuit.Instance r t) (h : IsolationOutcome n) (eta : BinaryWord n) :
    (sourceDataInputs r t n).tape (sourceDataBits a h eta) = h.2 := by
  apply Prod.ext
  · funext j i
    simp [SourceInputs.tape, sourceDataInputs, sourceDataBits]
    change h.2.1 (finProdFinEquiv.symm (finProdFinEquiv (j, i))).1
      (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2 = h.2.1 j i
    rw [Equiv.symm_apply_apply]
  · funext j
    simp [SourceInputs.tape, sourceDataInputs, sourceDataBits]

@[simp] theorem sourceDataInputs_maskWord {r t n : Nat}
    (a : SourcePaddingCircuit.Instance r t) (h : IsolationOutcome n) (eta : BinaryWord n) :
    (sourceDataInputs r t n).maskWord (sourceDataBits a h eta) = eta := by
  funext i
  simp [SourceInputs.maskWord, sourceDataInputs, sourceDataBits]

@[simp] theorem sourceDataInputs_menu {r t n : Nat}
    (a : SourcePaddingCircuit.Instance r t) (h : IsolationOutcome n) (eta : BinaryWord n)
    (j : Fin (isolationMenuLength n)) :
    ((sourceDataInputs r t n).menu j).eval (sourceDataBits a h eta) 0 = decide (j = h.1) := by
  simp [sourceDataInputs, sourceDataBits]

/-- A fixed template whose varying fields all enter through the flat input word. -/
def ordinarySourceTemplate (r d t B F : Nat) :
    Template (sourceDataLength r t (SourceEncoding.bitLength r d B))
      (SourceEncoding.bitLength r d B + 2) 1 :=
  sourceTemplate B F (sourceDataInputs r t (SourceEncoding.bitLength r d B))

/-- Exact original circuit syntax for every matrix, full tape, menu slot and mask. -/
theorem ordinarySourceTemplate_exact {r d t : Nat} (B F : Nat)
    (a : SourcePaddingCircuit.Instance r t)
    (h : IsolationOutcome (SourceEncoding.bitLength r d B))
    (eta : BinaryWord (SourceEncoding.bitLength r d B)) :
    (ordinarySourceTemplate r d t B F).evalTemplate (sourceDataBits a h eta) =
      SourcePaddingCircuit.sourceCircuit B F a h eta := by
  simpa [ordinarySourceTemplate] using
    eval_sourceTemplate B F (sourceDataInputs r t (SourceEncoding.bitLength r d B))
      h.1 (sourceDataBits a h eta) (sourceDataInputs_menu a h eta)

/-- The flat data has polynomial length even with an explicitly represented menu. -/
theorem sourceDataLength_le (r t n : Nat) :
    sourceDataLength r t n ≤ t*r + 2*(n+1)*n + 5*n + 4 := by
  have h := SourcePaddingCircuit.isolationMenuLength_le_linear n
  have hm := Nat.mul_le_mul_right n h
  unfold sourceDataLength
  omega

@[simp] theorem capacity_sourceRowTermTemplate {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) (j : Fin t) (k : Fin d)
    (negative : Bool) (i : Fin r) :
    (sourceRowTermTemplate B bits j k negative i).capacity =
      2 * magnitudeWidth B + (if negative then 2 else 3) := by
  cases negative <;> simp [sourceRowTermTemplate, Template.bit, Template.capacity]
  omega

@[simp] theorem capacity_sourceRowSummandsTemplate {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) (j : Fin t) (k : Fin d) (negative : Bool) :
    (∑ i, (sourceRowSummandsTemplate B bits j k negative i).capacity) =
      r * (2 * magnitudeWidth B + (if negative then 2 else 3)) + 1 := by
  rw [Fin.sum_univ_castSucc]
  simp [sourceRowSummandsTemplate, Template.capacity]

@[simp] theorem capacity_sourceRowSumTemplate {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) (j : Fin t) (k : Fin d) (negative : Bool) :
    (sourceRowSumTemplate B bits j k negative).capacity =
      r * (2 * magnitudeWidth B + (if negative then 2 else 3)) + 2 +
        (r+1) * (1+19*SourceCircuit.workWidth r d B) := by
  simp only [sourceRowSumTemplate, Template.capacity_sumWords,
    capacity_sourceRowSummandsTemplate]

/-- Both matrix-bit branches, including zero words, are charged in this bound. -/
def sourceRowTemplateCapacity (r d B : Nat) : Nat :=
  r * (8 * magnitudeWidth B + 10) + 10 +
    4*(r+1)*(1+19*SourceCircuit.workWidth r d B) + 40*SourceCircuit.workWidth r d B

@[simp] theorem capacity_sourceRowTemplate {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) (j : Fin t) (k : Fin d) :
    (sourceRowTemplate B bits j k).capacity = sourceRowTemplateCapacity r d B := by
  simp [sourceRowTemplate, sourceRowTemplateCapacity]
  ring

@[simp] theorem capacity_sourceRowsTemplate {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) :
    (sourceRowsTemplate (d := d) B bits).capacity = t*d*(sourceRowTemplateCapacity r d B+2) := by
  simp [sourceRowsTemplate]
  ring

def sourceCoreTemplateBound (r d t B : Nat) : Nat :=
  r*d*(40*magnitudeWidth B+7) + t*d*(sourceRowTemplateCapacity r d B+2) +
    SourceCircuit.normCost r d B + 4

theorem capacity_sourceCoreTemplate_le {data r d t : Nat} (B F : Nat)
    (bits : Fin t → Fin r → Fin data) :
    (sourceCoreTemplate (d := d) B F bits).capacity ≤ sourceCoreTemplateBound r d t B := by
  simp only [sourceCoreTemplate, Template.capacity, SourceCircuit.canonicalCircuit_gates,
    capacity_sourceRowsTemplate, Circuit.gates_and]
  have h := SourceCircuit.normCircuit_gates_le r d B F
  unfold sourceCoreTemplateBound
  omega

@[simp] theorem capacity_sourceMaskTemplate {data n : Nat} (bits : Fin n → Fin data) :
    (sourceMaskTemplate bits).capacity = n := by
  simp [sourceMaskTemplate, Template.capacity, sourceMaskBitTemplate, Template.bit]

@[simp] theorem capacity_sourceAffineRowTemplate {data n : Nat}
    (bits : Fin n → Fin data) (offset : Fin data) :
    (sourceAffineRowTemplate bits offset).capacity = 4*n+1 := by
  simp [sourceAffineRowTemplate, Template.capacity, sourceAffineSeedTemplate,
    sourceAffineTermTemplate, Template.bit]

@[simp] theorem capacity_sourceHashPrefixTemplate {data r t n : Nat}
    (s : SourceInputs data r t n) (slot : Fin (isolationMenuLength n)) :
    (sourceHashPrefixTemplate s slot).capacity = isolationMenuIndex slot * (4*n+3) := by
  simp [sourceHashPrefixTemplate]
  ring

/-- Enumerating the linear menu incurs at most quadratic prefix duplication. -/
theorem capacity_sourceHashTemplate_le {data r t n : Nat} (s : SourceInputs data r t n) :
    (sourceHashTemplate s).capacity ≤ (isolationMenuLength n)^2 * (4*n+3) := by
  simp only [sourceHashTemplate, Template.capacity_casesByIndex, Template.capacity,
    Circuit.gates_select, Nat.zero_add, capacity_sourceHashPrefixTemplate]
  calc
    _ ≤ ∑ _i : Fin (isolationMenuLength n), isolationMenuLength n * (4*n+3) :=
      Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (isolationMenuIndex_le i))
    _ = _ := by simp; ring

/-- An explicit polynomial structural gate capacity, including both data branches. -/
def sourceTemplateCapacityBound (r d t B : Nat) : Nat :=
  let n := SourceEncoding.bitLength r d B
  n + sourceCoreTemplateBound r d t B + (2*(n+1))^2*(4*n+3) + 2

theorem capacity_sourceTemplate_le {data r d t : Nat} (B F : Nat)
    (s : SourceInputs data r t (SourceEncoding.bitLength r d B)) :
    (sourceTemplate B F s).capacity ≤ sourceTemplateCapacityBound r d t B := by
  simp only [sourceTemplate, Template.capacity, capacity_sourceMaskTemplate, Circuit.gates_and]
  have hc := capacity_sourceCoreTemplate_le (d := d) B F s.matrix
  have hh := capacity_sourceHashTemplate_le s
  have hl := SourcePaddingCircuit.isolationMenuLength_le_linear (SourceEncoding.bitLength r d B)
  have hl2 := Nat.mul_le_mul hl hl
  have hm := Nat.mul_le_mul_right (4*SourceEncoding.bitLength r d B+3) hl2
  simp only [← pow_two] at hm
  dsimp only [sourceTemplateCapacityBound]
  omega

theorem capacity_ordinarySourceTemplate_le (r d t B F : Nat) :
    (ordinarySourceTemplate r d t B F).capacity ≤ sourceTemplateCapacityBound r d t B :=
  capacity_sourceTemplate_le B F _

/-- Local syntax size counts both matrix alternatives and their selector test. -/
def sourceRowTermSizeBound (data r d B : Nat) : Nat :=
  data + 3*SourceCircuit.inputs r d B + 3*SourceCircuit.workWidth r d B +
    2*magnitudeWidth B + 6

theorem size_sourceRowTermTemplate_le {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) (j : Fin t) (k : Fin d)
    (negative : Bool) (i : Fin r) :
    (sourceRowTermTemplate B bits j k negative i).size ≤ sourceRowTermSizeBound data r d B := by
  cases negative <;>
    simp [sourceRowTermTemplate, Template.bit, Template.size, sourceRowTermSizeBound] <;> omega

def sourceRowSumSizeBound (data r d B : Nat) : Nat :=
  let n := SourceCircuit.inputs r d B
  let w := SourceCircuit.workWidth r d B
  r*sourceRowTermSizeBound data r d B + 2*(n+w+2) + (r+1)*(4*n+23*w+8)

theorem size_sourceRowSumTemplate_le {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) (j : Fin t) (k : Fin d) (negative : Bool) :
    (sourceRowSumTemplate B bits j k negative).size ≤ sourceRowSumSizeBound data r d B := by
  have hs : (∑ i : Fin r, (sourceRowTermTemplate B bits j k negative i).size) ≤
      r*sourceRowTermSizeBound data r d B := by
    calc
      _ ≤ ∑ _i : Fin r, sourceRowTermSizeBound data r d B :=
        Finset.sum_le_sum (fun i _ => size_sourceRowTermTemplate_le B bits j k negative i)
      _ = _ := by simp
  simp only [sourceRowSumTemplate, Template.size_sumWords, Fin.sum_univ_castSucc,
    sourceRowSummandsTemplate, Fin.lastCases_castSucc, Fin.lastCases_last,
    Template.size, Circuit.gates_constWord]
  dsimp only [sourceRowSumSizeBound]
  omega

def sourceRowSizeBound (data r d B : Nat) : Nat :=
  4*sourceRowSumSizeBound data r d B + 10*SourceCircuit.inputs r d B +
    44*SourceCircuit.workWidth r d B+27

theorem size_sourceRowTemplate_le {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) (j : Fin t) (k : Fin d) :
    (sourceRowTemplate B bits j k).size ≤ sourceRowSizeBound data r d B := by
  simp only [sourceRowTemplate, Template.size_checkEQ]
  have h0 := size_sourceRowSumTemplate_le B bits j k false
  have h1 := size_sourceRowSumTemplate_le B bits j k true
  unfold sourceRowSizeBound
  omega

def sourceRowsSizeBound (data r d t B : Nat) : Nat :=
  SourceCircuit.inputs r d B+2 +
    t*d*(sourceRowSizeBound data r d B+2*SourceCircuit.inputs r d B+9)

theorem size_sourceRowsTemplate_le {data r d t : Nat} (B : Nat)
    (bits : Fin t → Fin r → Fin data) :
    (sourceRowsTemplate (d := d) B bits).size ≤ sourceRowsSizeBound data r d t B := by
  have hs : (∑ jk : Fin (t*d),
      (sourceRowTemplate B bits (finProdFinEquiv.symm jk).1 (finProdFinEquiv.symm jk).2).size) ≤
      t*d*sourceRowSizeBound data r d B := by
    calc
      _ ≤ ∑ _jk : Fin (t*d), sourceRowSizeBound data r d B :=
        Finset.sum_le_sum (fun jk _ => size_sourceRowTemplate_le B bits _ _)
      _ = _ := by simp
  simp only [sourceRowsTemplate, Template.size_all]
  unfold sourceRowsSizeBound
  nlinarith

def sourceCoreSizeBound (data r d t B : Nat) : Nat :=
  sourceRowsSizeBound data r d t B + r*d*(40*magnitudeWidth B+7) +
    SourceCircuit.normCost r d B + 6*SourceCircuit.inputs r d B+22

theorem size_sourceCoreTemplate_le {data r d t : Nat} (B F : Nat)
    (bits : Fin t → Fin r → Fin data) :
    (sourceCoreTemplate (d := d) B F bits).size ≤ sourceCoreSizeBound data r d t B := by
  simp only [sourceCoreTemplate, Template.size, SourceCircuit.canonicalCircuit_gates,
    Circuit.gates_and]
  have hr := size_sourceRowsTemplate_le (d := d) B bits
  have hn := SourceCircuit.normCircuit_gates_le r d B F
  unfold sourceCoreSizeBound
  omega

def sourceMaskSize (data n : Nat) : Nat :=
  3*(n+2)+5 + n*(data+4*(n+2)+8)

@[simp] theorem size_sourceMaskTemplate {data n : Nat} (bits : Fin n → Fin data) :
    (sourceMaskTemplate bits).size = sourceMaskSize data n := by
  simp [sourceMaskTemplate, Template.size, sourceMaskBitTemplate, Template.bit, sourceMaskSize]
  ring

def sourceAffineRowSize (data n : Nat) : Nat :=
  (n+1)*(data+3*(n+2)+6) + n*(2*(n+2)+11) + (n+2)+6

@[simp] theorem size_sourceAffineRowTemplate {data n : Nat}
    (bits : Fin n → Fin data) (offset : Fin data) :
    (sourceAffineRowTemplate bits offset).size = sourceAffineRowSize data n := by
  simp [sourceAffineRowTemplate, Template.size, sourceAffineSeedTemplate,
    sourceAffineTermTemplate, Template.bit, sourceAffineRowSize]
  ring

@[simp] theorem size_sourceHashPrefixTemplate {data r t n : Nat}
    (s : SourceInputs data r t n) (slot : Fin (isolationMenuLength n)) :
    (sourceHashPrefixTemplate s slot).size =
      (n+2)+2 + isolationMenuIndex slot * (sourceAffineRowSize data n+2*(n+2)+9) := by
  simp [sourceHashPrefixTemplate]
  ring

/-- Linear-menu duplication with every zero-gate branch node explicitly counted. -/
def sourceHashSizeBound (data n : Nat) : Nat :=
  (n+2)+2 + 2*(n+1)*(data+2*(n+2)+4 +
    2*(n+1)*(sourceAffineRowSize data n+2*(n+2)+9))

theorem size_sourceHashTemplate_le {data r t n : Nat} (s : SourceInputs data r t n) :
    (sourceHashTemplate s).size ≤ sourceHashSizeBound data n + ∑ i, (s.menu i).gates := by
  have hL := SourcePaddingCircuit.isolationMenuLength_le_linear n
  have hp (i : Fin (isolationMenuLength n)) :
      (sourceHashPrefixTemplate s i).size ≤
        (n+2)+2 + 2*(n+1)*(sourceAffineRowSize data n+2*(n+2)+9) := by
    rw [size_sourceHashPrefixTemplate]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((isolationMenuIndex_le i).trans hL)) _
  have hs : (∑ i, (sourceHashPrefixTemplate s i).size) ≤
      isolationMenuLength n *((n+2)+2 +
        2*(n+1)*(sourceAffineRowSize data n+2*(n+2)+9)) := by
    calc
      _ ≤ ∑ _i : Fin (isolationMenuLength n), ((n+2)+2 +
          2*(n+1)*(sourceAffineRowSize data n+2*(n+2)+9)) :=
        Finset.sum_le_sum (fun i _ => hp i)
      _ = _ := by simp
  have hm := Nat.mul_le_mul_right
    (data+2*(n+2)+4 + 2*(n+1)*(sourceAffineRowSize data n+2*(n+2)+9)) hL
  simp only [sourceHashTemplate, Template.size_casesByIndex, Template.size, Circuit.gates_select]
  unfold sourceHashSizeBound
  nlinarith

/-- Structural polynomial bound, separate from any claimed serializer running time. -/
def ordinarySourceTemplateSizeBound (r d t B : Nat) : Nat :=
  let n := SourceEncoding.bitLength r d B
  let data := sourceDataLength r t n
  sourceMaskSize data n + sourceCoreSizeBound data r d t B +
    sourceHashSizeBound data n + 3*(n+2)+11

theorem size_ordinarySourceTemplate_le (r d t B F : Nat) :
    (ordinarySourceTemplate r d t B F).size ≤ ordinarySourceTemplateSizeBound r d t B := by
  have hc := size_sourceCoreTemplate_le (r := r) (d := d) (t := t) B F
    (sourceDataInputs r t (SourceEncoding.bitLength r d B)).matrix
  have hh := size_sourceHashTemplate_le (sourceDataInputs r t (SourceEncoding.bitLength r d B))
  have hg : (∑ i, ((sourceDataInputs r t (SourceEncoding.bitLength r d B)).menu i).gates) = 0 := by
    simp [sourceDataInputs]
  simp only [hg, Nat.add_zero] at hh
  simp only [ordinarySourceTemplate, sourceTemplate, Template.size, size_sourceMaskTemplate,
    Circuit.gates_and]
  dsimp only [ordinarySourceTemplateSizeBound]
  omega

end NuSeal.SourceProgramSerialization
