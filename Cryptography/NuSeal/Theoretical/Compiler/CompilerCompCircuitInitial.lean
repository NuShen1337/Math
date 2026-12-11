import Theoretical.Compiler.CompilerCompCircuitArithmetic
import Theoretical.Compiler.CompilerDescription
import Theoretical.Primitives.KEStatementEncodingArithmetic

set_option backward.isDefEq.respectTransparency false

/-!
# Descriptor-controlled initial compiler matrix entries

Fixed graph clauses are literal constants. A descriptor unit clause selects
between its true and false coefficient rows using one ordinary input bit.
The `[I | Z]` block reads raw coefficient words and reduces them with the
proved NAND divider. No pre-encoded public matrix is supplied to this circuit.
-/
namespace NuSeal.CompilerCompCircuit
open Compiler CompilerMatrix RingEncoding NandArithmetic

/-- Clause syntax that keeps descriptor pin values as ordinary input data. -/
inductive ClauseSpec (V : Type*) (m : Nat) where
  | fixed : Clause V → ClauseSpec V m
  | pin : V → Fin m → ClauseSpec V m

def ClauseSpec.eval {V : Type*} {m : Nat} (s : ClauseSpec V m) (x : Fin m → Bool) : Clause V :=
  match s with
  | .fixed c => c
  | .pin v b => pinClause v (x b)

/-- This list depends on the graph only, before any descriptor bits arrive. -/
def descriptorSpecs {s a m : Nat} (g : EvaluatorGraph s a m) : List (ClauseSpec (Fin m) s) :=
  g.program.clauses.map ClauseSpec.fixed ++
    List.ofFn (fun i : Fin s => ClauseSpec.pin (g.program.inputWire (descriptorSlot i)) i) ++
    [ClauseSpec.fixed (pinClause (g.program.inputWire (zeroSlot s a)) false),
      ClauseSpec.fixed (pinClause (g.program.inputWire (oneSlot s a)) true),
      ClauseSpec.fixed (pinClause g.output true)]

/-- Exact original clause order, including both constant pins and output pin. -/
theorem descriptorSpecs_eval {s a m : Nat} (g : EvaluatorGraph s a m) (code : Fin s → Bool) :
    (descriptorSpecs g).map (fun c => c.eval code) = (g.pinned code).clauses := by
  simp [descriptorSpecs, ClauseSpec.eval, EvaluatorGraph.pinned, PinnedProgram.clauses,
    List.map_append, List.map_map, Function.comp_def, List.map_ofFn, List.append_assoc]

inductive ControlledInt (m : Nat) where
  | fixed : Int → ControlledInt m
  | choose : Fin m → Int → Int → ControlledInt m

def ControlledInt.eval {m : Nat} (c : ControlledInt m) (x : Fin m → Bool) : Int :=
  match c with
  | .fixed v => v
  | .choose bit yes no => if x bit then yes else no

/-- Degree-zero core coefficient, with at most one descriptor-controlled choice. -/
def coreCell {V C P : Type*} [DecidableEq V] [DecidableEq C] [DecidableEq P] {m : Nat}
    (specs : C → ClauseSpec V m) :
    CoreRow (ExtendedVar V C) C P → CoreColumn (ExtendedVar V C) P → ControlledInt m
  | .inl v, j => .fixed (coordinateRow (.inl v) j + coordinateRow (.inr (.inl v)) j)
  | .inr (.inl p), j => .fixed (coordinateRow (.inr (.inr p)) j)
  | .inr (.inr c), j => match specs c with
    | .fixed cl => .fixed (coreMatrix (fun _ : C => cl) (.inr (.inr c)) j)
    | .pin v bit => .choose bit
        (coreMatrix (fun _ : C => pinClause v true) (.inr (.inr c)) j)
        (coreMatrix (fun _ : C => pinClause v false) (.inr (.inr c)) j)

theorem coreCell_eval {V C P : Type*} [DecidableEq V] [DecidableEq C] [DecidableEq P] {m : Nat}
    (specs : C → ClauseSpec V m) (x : Fin m → Bool)
    (i : CoreRow (ExtendedVar V C) C P) (j : CoreColumn (ExtendedVar V C) P) :
    (coreCell specs i j).eval x = coreMatrix (fun c => (specs c).eval x) i j := by
  rcases i with v | p | c
  · rfl
  · rfl
  · cases h : specs c with
    | fixed cl => simp [coreCell, h, ControlledInt.eval, ClauseSpec.eval, coreMatrix]
    | pin v bit => cases hb : x bit <;>
        simp [coreCell, h, ControlledInt.eval, ClauseSpec.eval, coreMatrix, hb]

/-- A fixed public integer is embedded as its canonical residue bits. -/
noncomputable def integerWord {m : Nat} (one : Fin m) (w q : Nat) (v : Int) : Circuit m (w+1) :=
  Circuit.constWord one (w+1) (v : ZMod q).val

/-- One mux suffices for a descriptor pin; its value is never compiled into the graph. -/
noncomputable def controlledWord {m : Nat} (one : Fin m) (w q : Nat)
    (v : ControlledInt m) : Circuit m (w+1) :=
  match v with
  | .fixed c => integerWord one w q c
  | .choose bit yes no => Circuit.muxWords (Circuit.select (fun _ : Fin 1 => bit))
      (integerWord one w q yes) (integerWord one w q no)

theorem integerWord_cast {m : Nat} (one : Fin m) (w q : Nat) (v : Int)
    (x : Fin m → Bool) (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w) :
    (wordValue ((integerWord one w q v).eval x) : ZMod q) = (v : ZMod q) := by
  let : NeZero q := ⟨by omega⟩
  rw [integerWord, Circuit.constWord_value _ _ _ _ ho]
  · exact ZMod.natCast_zmod_val _
  · exact (ZMod.val_lt _).trans_le (hfit.trans (by simp [pow_succ]))

theorem controlledWord_cast {m : Nat} (one : Fin m) (w q : Nat) (v : ControlledInt m)
    (x : Fin m → Bool) (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w) :
    (wordValue ((controlledWord one w q v).eval x) : ZMod q) = (v.eval x : ZMod q) := by
  cases v with
  | fixed c => exact integerWord_cast one w q c x ho hq hfit
  | choose bit yes no =>
    simp only [controlledWord, Circuit.eval_muxWords, Circuit.eval_select, Function.comp_def,
      ControlledInt.eval]
    split_ifs <;> exact integerWord_cast one w q _ x ho hq hfit

@[simp] theorem integerWord_gates {m : Nat} (one : Fin m) (w q : Nat) (v : Int) :
    (integerWord one w q v).gates = 1 := by simp [integerWord]

theorem controlledWord_gates_le {m : Nat} (one : Fin m) (w q : Nat) (v : ControlledInt m) :
    (controlledWord one w q v).gates ≤ 2+8*(w+1) := by
  cases v <;> simp [controlledWord] ; omega

/-- Exact input-driven initial scalar cell; raw Z is a word location, not a value. -/
inductive InitialCell (m rawWidth : Nat) where
  | integer : ControlledInt m → InitialCell m rawWidth
  | raw : (Fin rawWidth → Fin m) → InitialCell m rawWidth

def InitialCell.value {m rawWidth : Nat} (q : Nat) (c : InitialCell m rawWidth)
    (x : Fin m → Bool) : ZMod q :=
  match c with
  | .integer v => (v.eval x : ZMod q)
  | .raw bits => (wordValue (x ∘ bits) : ZMod q)

noncomputable def initialWord {m rawWidth : Nat} (one : Fin m) (w q : Nat)
    (c : InitialCell m rawWidth) : Circuit m (w+1) :=
  match c with
  | .integer v => controlledWord one w q v
  | .raw bits => Circuit.modWord one (Circuit.select bits) w q

theorem initialWord_cast {m rawWidth : Nat} (one : Fin m) (w q : Nat)
    (c : InitialCell m rawWidth) (x : Fin m → Bool)
    (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w) :
    (wordValue ((initialWord one w q c).eval x) : ZMod q) = c.value q x := by
  cases c with
  | integer v => exact controlledWord_cast one w q v x ho hq hfit
  | raw bits =>
    simp only [initialWord, Circuit.modWord_value _ _ _ _ _ ho hq hfit,
      Circuit.eval_select, InitialCell.value, ZMod.natCast_mod]

/-- Public polynomial budget, valid for both descriptor and raw-tape cells. -/
def initialGateBound (w rawWidth : Nat) : Nat := 2+8*(w+1)+rawWidth*(48*(w+1)+2)

theorem initialWord_gates_le {m rawWidth : Nat} (one : Fin m) (w q : Nat)
    (c : InitialCell m rawWidth) :
    (initialWord one w q c).gates ≤ initialGateBound w rawWidth := by
  cases c with
  | integer v =>
    exact (controlledWord_gates_le one w q v).trans (by unfold initialGateBound; omega)
  | raw bits => simp [initialWord, initialGateBound]; omega

/-- Every coefficient of the actual diagonal core / identity / raw-Z padding. -/
def initialCell {V C P U W : Type*} [DecidableEq V] [DecidableEq C]
    [DecidableEq P] [DecidableEq U] {m rawWidth d : Nat}
    (specs : C → ClauseSpec V m) (Z : Matrix U W (Fin d → Fin rawWidth → Fin m)) :
    (CoreRow (ExtendedVar V C) C P ⊕ U) →
      FullColumn (ExtendedVar V C) P (U ⊕ W) → Fin d → InitialCell m rawWidth
  | .inl i, .inl j, k => .integer (if k.val = 0 then coreCell specs i j else .fixed 0)
  | .inl _, .inr _, _ => .integer (.fixed 0)
  | .inr _, .inl _, _ => .integer (.fixed 0)
  | .inr u, .inr (.inl v), k => .integer (.fixed (if u = v ∧ k.val = 0 then 1 else 0))
  | .inr u, .inr (.inr v), k => .raw (Z u v k)

section Quotient
variable {q d : Nat} [Fact (1 < q)]

/-- Coefficients of actual constant polynomials in the fixed quotient basis. -/
theorem constant_coefficient (hd : 0 < d) (c : Int) (k : Fin d) :
    coeffEquiv (q := q) hd (c : Rq q d) k = if k.val = 0 then (c : ZMod q) else 0 := by
  rw [← encode_constantCoeff hd c]
  simp only [encode, LinearEquiv.apply_symm_apply, constantCoeff, coefficientZero]
  by_cases hk : k.val = 0
  · have he : k = ⟨0, hd⟩ := Fin.ext hk
    simp [he]
  · have he : k ≠ ⟨0, hd⟩ := fun h => hk (congrArg Fin.val h)
    simp [he, hk]

/-- Interpret every raw filler word through the genuine quotient encoding. -/
noncomputable def inputZ {U W : Type*} {m rawWidth : Nat} (hd : 0 < d)
    (Z : Matrix U W (Fin d → Fin rawWidth → Fin m)) (x : Fin m → Bool) : Matrix U W (Rq q d) :=
  fun u v => encode hd (fun k => (wordValue (x ∘ Z u v k) : Int))

/-- This is the actual unmixed matrix, not a supplied encoded-matrix input. -/
theorem initialCell_coefficient {V C P U W : Type*} [DecidableEq V] [DecidableEq C]
    [DecidableEq P] [DecidableEq U] {m rawWidth : Nat} (hd : 0 < d)
    (specs : C → ClauseSpec V m) (Z : Matrix U W (Fin d → Fin rawWidth → Fin m))
    (x : Fin m → Bool) (i : CoreRow (ExtendedVar V C) C P ⊕ U)
    (j : FullColumn (ExtendedVar V C) P (U ⊕ W)) (k : Fin d) :
    (initialCell specs Z i j k).value q x =
      coeffEquiv hd (unmixedMatrix (fun c => (specs c).eval x) (inputZ hd Z x) i j) k := by
  rcases i with i | u
  · rcases j with j | j
    · simp only [initialCell, InitialCell.value, unmixedMatrix, coreRingMatrix, constant_coefficient]
      split_ifs
      · exact congrArg (fun z : Int => (z : ZMod q)) (coreCell_eval specs x i j)
      · simp [ControlledInt.eval]
    · simp [initialCell, InitialCell.value, ControlledInt.eval, unmixedMatrix]
  · rcases j with j | v | v
    · simp [initialCell, InitialCell.value, ControlledInt.eval, unmixedMatrix]
    · have h1 := constant_coefficient (q := q) hd (1 : Int) k
      simp only [Int.cast_one] at h1
      by_cases huv : u = v <;> by_cases hk : k.val = 0 <;>
        simp [initialCell, InitialCell.value, ControlledInt.eval, unmixedMatrix, huv, hk, h1]
    · simp [initialCell, InitialCell.value, unmixedMatrix, inputZ, encode]

/-- Actual NAND output equals each original initial quotient coefficient. -/
theorem initialWord_unmixed {V C P U W : Type*} [DecidableEq V] [DecidableEq C]
    [DecidableEq P] [DecidableEq U] {m rawWidth : Nat} (hd : 0 < d)
    (one : Fin m) (w : Nat) (specs : C → ClauseSpec V m)
    (Z : Matrix U W (Fin d → Fin rawWidth → Fin m)) (x : Fin m → Bool)
    (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w)
    (i : CoreRow (ExtendedVar V C) C P ⊕ U)
    (j : FullColumn (ExtendedVar V C) P (U ⊕ W)) (k : Fin d) :
    (wordValue ((initialWord one w q (initialCell specs Z i j k)).eval x) : ZMod q) =
      coeffEquiv hd (unmixedMatrix (fun c => (specs c).eval x) (inputZ hd Z x) i j) k := by
  rw [initialWord_cast one w q _ x ho hq hfit, initialCell_coefficient hd]

/-- Target coefficients have the same generated norm pins and zero padding. -/
def targetCell {V C P U : Type*} {m rawWidth : Nat}
    (pin : P → Int) : CoreRow V C P ⊕ U → Fin d → InitialCell m rawWidth
  | .inl i, k => .integer (.fixed (if k.val = 0 then coreTarget pin i else 0))
  | .inr _, _ => .integer (.fixed 0)

theorem targetCell_coefficient {V C P U : Type*} {m rawWidth : Nat}
    (hd : 0 < d) (pin : P → Int) (x : Fin m → Bool)
    (i : CoreRow V C P ⊕ U) (k : Fin d) :
    (targetCell (m := m) (rawWidth := rawWidth) pin i k).value q x =
      coeffEquiv hd (unmixedTarget pin i) k := by
  rcases i with i | i
  · simp only [targetCell, InitialCell.value, ControlledInt.eval, unmixedTarget, Sum.elim_inl,
      constant_coefficient]
    split_ifs <;> simp
  · simp [targetCell, InitialCell.value, ControlledInt.eval, unmixedTarget]

end Quotient
end NuSeal.CompilerCompCircuit
