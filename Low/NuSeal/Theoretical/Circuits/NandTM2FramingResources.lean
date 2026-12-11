import Theoretical.Circuits.NandTM2FramingComputable

/-!
# Measured finite control, including callback truth tables

Counting labels alone would not rule out hidden work in TM2 callbacks. Here
callbacks range only over the three scratch values and three head values. The
complete truth tables and all finite jump targets are serialized below. Every
statement has bounded syntax, and the whole control description has an explicit
quadratic bound in the compiled literal size. Unary target names are deliberately
conservative; no uncharged infinite table or external oracle is used.
-/
namespace NuSeal.NandTM2Framing
open Turing Compiler NandArithmetic
open NandTM2 (Stack Register)

/-- Explicit finite-control enumeration; no circuit syntax is carried in a label. -/
def labelEquiv (h p : Nat) : Label h p ≃
    (Fin (h + 1) ⊕ Fin (p + 1)) ⊕ (Bool ⊕ NandTM2.Label) where
  toFun
    | .park => .inr (.inl false)
    | .restore => .inr (.inl true)
    | .header i => .inl (.inl i)
    | .suffix i => .inl (.inr i)
    | .interp l => .inr (.inr l)
  invFun
    | .inr (.inl false) => .park
    | .inr (.inl true) => .restore
    | .inl (.inl i) => .header i
    | .inl (.inr i) => .suffix i
    | .inr (.inr l) => .interp l
  left_inv l := by cases l <;> rfl
  right_inv l := by rcases l with (i | (b | l)); cases i <;> rfl; cases b <;> rfl; rfl

theorem labels_card (h p : Nat) : Fintype.card (Label h p) = h + p + 30 := by
  have hn : Fintype.card NandTM2.Label = 26 := NandTM2.labels_card
  rw [Fintype.card_congr (labelEquiv h p)]
  simp [hn]
  omega

/-- Total syntax-tree nodes, counting both arms of a branch. -/
def statementNodes {L : Type} : TM2.Stmt (fun _ : Stack => Bool) L Register → Nat
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => 1 + statementNodes q
  | .branch _ q r => 1 + statementNodes q + statementNodes r
  | .goto _ | .halt => 1

@[simp] theorem lift_statementNodes {h p : Nat} (q : NandTM2.Stmt) :
    statementNodes (liftStmt (h := h) (p := p) q) = statementNodes q := by
  induction q <;> simp_all [liftStmt, statementNodes]

theorem interpreter_statementNodes (l : NandTM2.Label) :
    statementNodes (NandTM2.program l) ≤ 16 := by
  cases l <;> simp [statementNodes, NandTM2.program, NandTM2.move,
    NandTM2.jump, NandTM2.bitJump, NandTM2.stop]

theorem program_statementNodes (header suffix : List Bool)
    (l : Label header.length suffix.length) :
    statementNodes (program header suffix l) ≤ 16 := by
  cases l with
  | park => simp [program, jump, statementNodes]
  | restore => simp [program, jump, statementNodes]
  | header i => cases i using Fin.cases <;> simp [program, jump, statementNodes]
  | suffix i => cases i using Fin.cases <;> simp [program, jump, statementNodes]
  | interp l => simpa [program] using interpreter_statementNodes l

/-- Maximum primitive operations on any one branch of a transition. -/
def primitiveBound {L : Type} : TM2.Stmt (fun _ : Stack => Bool) L Register → Nat
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => 1 + primitiveBound q
  | .branch _ q r => 1 + max (primitiveBound q) (primitiveBound r)
  | .goto _ | .halt => 1

@[simp] theorem lift_primitiveBound {h p : Nat} (q : NandTM2.Stmt) :
    primitiveBound (liftStmt (h := h) (p := p) q) = NandTM2.primitiveBound q := by
  induction q <;> simp_all [liftStmt, primitiveBound, NandTM2.primitiveBound]

theorem program_primitive_bound (header suffix : List Bool)
    (l : Label header.length suffix.length) : primitiveBound (program header suffix l) ≤ 8 := by
  cases l with
  | park => simp [program, jump, primitiveBound]
  | restore => simp [program, jump, primitiveBound]
  | header i => cases i using Fin.cases <;> simp [program, jump, primitiveBound]
  | suffix i => cases i using Fin.cases <;> simp [program, jump, primitiveBound]
  | interp l => simpa [program] using NandTM2.program_primitive_bound l

/-- All finite callback inputs, in a fixed, exhaustive order. -/
def registers : List Register := [none, some false, some true]

def registerCode : Register → List Bool
  | none => [false, false]
  | some false => [false, true]
  | some true => [true, false]

def stackCode : Stack → List Bool
  | .input => [false, false, false]
  | .count => [false, false, true]
  | .wires => [false, true, false]
  | .zipper => [false, true, true]
  | .reversed => [true, false, false]
  | .output => [true, false, true]

@[simp] theorem registerCode_length (r : Register) : (registerCode r).length = 2 := by
  cases r with
  | none => rfl
  | some b => cases b <;> rfl

@[simp] theorem stackCode_length (k : Stack) : (stackCode k).length = 3 := by
  cases k <;> rfl

/-- Unary finite label names. The enumeration exists independently of circuit evaluation. -/
noncomputable def labelCode {h p : Nat} (l : Label h p) : List Bool :=
  List.replicate ((Fintype.equivFin (Label h p)) l).val true ++ [false]

theorem labelCode_length_le {h p : Nat} (l : Label h p) :
    (labelCode l).length ≤ Fintype.card (Label h p) := by
  simp only [labelCode, List.length_append, List.length_replicate, List.length_singleton]
  exact ((Fintype.equivFin (Label h p)) l).isLt

theorem labelCode_injective (h p : Nat) : Function.Injective (labelCode (h := h) (p := p)) := by
  intro a b hab
  have hh := congrArg List.length hab
  simp only [labelCode, List.length_append, List.length_replicate, List.length_singleton] at hh
  apply (Fintype.equivFin (Label h p)).injective
  apply Fin.ext
  omega

/-- Prefix syntax encoding with full callback truth tables. Opcodes use three
bits, stacks use three bits, registers use two bits, labels use unary names.
The nested table of a peek/pop records all nine scratch/head input pairs. -/
noncomputable def statementBits {h p : Nat} : Stmt h p → List Bool
  | .push k f q => [false, false, false] ++ stackCode k ++ registers.map f ++ statementBits q
  | .peek k f q => [false, false, true] ++ stackCode k ++
      registers.flatMap (fun v => registers.flatMap (fun b => registerCode (f v b))) ++ statementBits q
  | .pop k f q => [false, true, false] ++ stackCode k ++
      registers.flatMap (fun v => registers.flatMap (fun b => registerCode (f v b))) ++ statementBits q
  | .load f q => [false, true, true] ++ registers.flatMap (fun v => registerCode (f v)) ++ statementBits q
  | .branch f q r => [true, false, false] ++ registers.map f ++ statementBits q ++ statementBits r
  | .goto f => [true, false, true] ++ registers.flatMap (fun v => labelCode (f v))
  | .halt => [true, true, false]

theorem statementBits_length_le {h p : Nat} (q : Stmt h p) :
    (statementBits q).length ≤ (3 * Fintype.card (Label h p) + 24) * statementNodes q := by
  induction q with
  | push k f q ih => simp [statementBits, registers, statementNodes]; nlinarith
  | peek k f q ih => simp [statementBits, registers, statementNodes]; nlinarith
  | pop k f q ih => simp [statementBits, registers, statementNodes]; nlinarith
  | load f q ih => simp [statementBits, registers, statementNodes]; nlinarith
  | branch f q r iq ir => simp [statementBits, registers, statementNodes]; nlinarith
  | goto f =>
    have h₀ := labelCode_length_le (f none)
    have h₁ := labelCode_length_le (f (some false))
    have h₂ := labelCode_length_le (f (some true))
    simp [statementBits, registers, statementNodes]
    omega
  | halt => simp [statementBits, statementNodes]

/-- All label/statement rows. This contains every literal bit and callback table. -/
noncomputable def controlDescription (header suffix : List Bool) : List Bool :=
  (List.ofFn (fun i : Fin (Fintype.card (Label header.length suffix.length)) =>
    let l := (Fintype.equivFin (Label header.length suffix.length)).symm i
    labelCode l ++ statementBits (program header suffix l))).flatten

theorem flatten_length_le {α : Type} (xs : List α) (f : α → List Bool) (bound : Nat)
    (hf : ∀ x, (f x).length ≤ bound) : (xs.flatMap f).length ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; nlinarith [hf x]

/-- A quadratic bound on actual serialized finite control, not merely label count. -/
theorem controlDescription_length_le (header suffix : List Bool) :
    (controlDescription header suffix).length ≤
      433 * (header.length + suffix.length + 30) ^ 2 := by
  let L := Fintype.card (Label header.length suffix.length)
  have hn (l : Label header.length suffix.length) :
      (labelCode l ++ statementBits (program header suffix l)).length ≤ L * 49 + 384 := by
    have h₁ := labelCode_length_le l
    have h₂ := statementBits_length_le (program header suffix l)
    have h₃ := program_statementNodes header suffix l
    simp only [List.length_append]
    dsimp [L]
    nlinarith
  have he : controlDescription header suffix =
      (List.ofFn (fun i : Fin L => i)).flatMap (fun i =>
        let l := (Fintype.equivFin (Label header.length suffix.length)).symm i
        labelCode l ++ statementBits (program header suffix l)) := by
    simp only [List.flatMap, List.map_ofFn]
    rfl
  rw [he]
  have hb := flatten_length_le (List.ofFn (fun i : Fin L => i)) _ (L * 49 + 384)
    (fun i => hn ((Fintype.equivFin (Label header.length suffix.length)).symm i))
  simp only [List.length_ofFn] at hb
  have hc : L = header.length + suffix.length + 30 := labels_card _ _
  have hL : L ≤ L ^ 2 := by nlinarith
  nlinarith

theorem circuit_labels_card {n k : Nat} (c : Circuit n k) :
    @Fintype.card (circuitMachine c).Λ (circuitMachine c).ΛFin = literalSize c + 30 := by
  change Fintype.card (Label (header n).length (suffix c).length) = _
  rw [labels_card, literalSize_eq]

theorem circuit_controlDescription_length_le {n k : Nat} (c : Circuit n k) :
    (controlDescription (header n) (suffix c)).length ≤ 433 * (literalSize c + 30) ^ 2 := by
  simpa only [literalSize_eq] using controlDescription_length_le (header n) (suffix c)

end NuSeal.NandTM2Framing
