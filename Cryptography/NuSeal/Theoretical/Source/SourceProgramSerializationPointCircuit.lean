import Theoretical.Source.SourceProgramSerializationCount
import Theoretical.Circuits.UniversalNandCode

/-!
# A polynomial ordinary-bit circuit emitting compact point-program descriptors

The point word is an ordinary dynamic input. The output contains exact compact
chronological indices, computed by prefix population-count DAGs. Every loop
ranges over public positions or possible prefix counts, never over point words.
The equality to the existing point compiler is established separately from
this circuit's independently proved bit-level behavior.
-/
namespace NuSeal.SourceProgramSerialization
open NandArithmetic UniversalNand
open scoped BigOperators

/-- Output address after all point blocks, including the empty-word convention. -/
def pointOutputAddress (n zeros : Nat) : Nat :=
  if n = 0 then n+1 else n+2 + (2*n+zeros) - 1

/-- One original point block. True target bits omit their negation NAND. -/
def pointBlockSelect (n i zeros : Nat) (b right : Bool) (j wire : Nat) : Bool :=
  let start := 2*i+zeros
  let neg := if b then 0 else 1
  let prev := if i = 0 then n+1 else n+2+start-1
  let lit := if b then i else n+2+start
  decide ((!b = true ∧ j = start ∧ wire = i) ∨
    (j = start+neg ∧ wire = (if right then lit else prev)) ∨
    (j = start+neg+1 ∧ wire = n+2+start+neg))

/-- Exact Boolean specification of an unpadded point-selector coordinate. -/
def pointActiveSelector {n : Nat} (x : Fin n → Bool) (right : Bool) (j wire : Nat) : Bool :=
  (List.finRange n).any (fun i => pointBlockSelect n i.val (falseBefore x i.val) (x i) right j wire)

def pointPaddedSelector {n : Nat} (x : Fin n → Bool) (right : Bool) (j wire : Nat) : Bool :=
  pointActiveSelector x right j wire ||
    decide (2*n+falseBefore x n ≤ j ∧ wire = pointOutputAddress n (falseBefore x n))

def pointDescriptor (n t : Nat) (x : Fin n → Bool) : Descriptor (n+2) t where
  left j wire := pointPaddedSelector x false j.val wire.val
  right j wire := pointPaddedSelector x true j.val wire.val
  output wire := decide (wire.val = pointOutputAddress n (falseBefore x n))

/-- Compare a single dynamic input with one public branch bit. -/
def targetLiteralCircuit (n : Nat) (i : Fin n) (b : Bool) : Circuit (n+2) 1 :=
  if b then Circuit.select (fun _ => i.castAdd 2)
  else Circuit.not.relabel (fun _ => i.castAdd 2)

theorem targetLiteralCircuit_eval {n : Nat} (i : Fin n) (b : Bool) (x : Fin n → Bool) :
    (targetLiteralCircuit n i b).eval (KESelectorCircuit.pinned x) 0 = decide (x i = b) := by
  cases b <;> cases hx : x i <;> simp [targetLiteralCircuit, hx, Function.comp_def]

theorem targetLiteralCircuit_gates_le (n : Nat) (i : Fin n) (b : Bool) :
    (targetLiteralCircuit n i b).gates ≤ 1 := by
  cases b <;> simp [targetLiteralCircuit]

def pointCandidateCircuit (n : Nat) (i : Fin n) (k : Fin (n+1))
    (b right : Bool) (j wire : Nat) : Circuit (n+2) 1 :=
  guardedCircuit (KESelectorCircuit.zero n) (pointBlockSelect n i.val k.val b right j wire)
    (((falseCountEqCircuit n i.val k).fanout (targetLiteralCircuit n i b)).comp Circuit.and)

theorem pointCandidateCircuit_eval {n : Nat} (i : Fin n) (k : Fin (n+1))
    (b right : Bool) (j wire : Nat) (x : Fin n → Bool) :
    (pointCandidateCircuit n i k b right j wire).eval (KESelectorCircuit.pinned x) 0 =
      (pointBlockSelect n i.val k.val b right j wire &&
        (decide (falseBefore x i.val = k.val) && decide (x i = b))) := by
  rw [pointCandidateCircuit, guardedCircuit_eval _ _ _ _ (KESelectorCircuit.pinned_zero x)]
  simp only [Circuit.eval_comp, Circuit.eval_and, Circuit.eval_fanout]
  change (pointBlockSelect n i.val k.val b right j wire &&
    ((falseCountEqCircuit n i.val k).eval (KESelectorCircuit.pinned x) 0 &&
    (targetLiteralCircuit n i b).eval (KESelectorCircuit.pinned x) 0)) = _
  rw [falseCountEqCircuit_eval, targetLiteralCircuit_eval]

theorem pointCandidateCircuit_gates_le (n : Nat) (i : Fin n) (k : Fin (n+1))
    (b right : Bool) (j wire : Nat) :
    (pointCandidateCircuit n i k b right j wire).gates ≤ falseCountEqBound n+3 := by
  apply (guardedCircuit_gates_le _ _ _).trans
  simp only [Circuit.gates_comp, Circuit.gates_fanout, Circuit.gates_and]
  have hc := falseCountEqCircuit_gates_le n i.val k
  have hl := targetLiteralCircuit_gates_le n i b
  omega

def pointActiveCircuit (n : Nat) (right : Bool) (j wire : Nat) : Circuit (n+2) 1 :=
  anyCircuit (KESelectorCircuit.zero n) (fun p : Fin (n*(n+1)) =>
    let i := (finProdFinEquiv.symm p).1
    let k := (finProdFinEquiv.symm p).2
    ((pointCandidateCircuit n i k false right j wire).fanout
      (pointCandidateCircuit n i k true right j wire)).comp Circuit.or)

theorem pointActiveCircuit_eval {n : Nat} (right : Bool) (j wire : Nat)
    (x : Fin n → Bool) :
    (pointActiveCircuit n right j wire).eval (KESelectorCircuit.pinned x) 0 =
      pointActiveSelector x right j wire := by
  apply Bool.eq_iff_iff.mpr
  rw [pointActiveCircuit, anyCircuit_eval _ _ _ (KESelectorCircuit.pinned_zero x)]
  simp only [Circuit.eval_comp, Circuit.eval_or, Circuit.eval_fanout]
  change (∃ p : Fin (n*(n+1)),
    ((pointCandidateCircuit n (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 false right j wire).eval _ 0 ||
     (pointCandidateCircuit n (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 true right j wire).eval _ 0) = true) ↔ _
  simp only [pointCandidateCircuit_eval, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    pointActiveSelector, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨p, h⟩
    rcases h with ⟨hb, hk, hx⟩ | ⟨hb, hk, hx⟩
    · refine ⟨(finProdFinEquiv.symm p).1, ?_⟩
      rw [hk, hx]
      exact hb
    · refine ⟨(finProdFinEquiv.symm p).1, ?_⟩
      rw [hk, hx]
      exact hb
  · rintro ⟨i, hi⟩
    let k : Fin (n+1) := ⟨falseBefore x i.val, Nat.lt_succ_of_le (falseBefore_le x i.val)⟩
    refine ⟨finProdFinEquiv (i,k), ?_⟩
    simp only [Equiv.symm_apply_apply]
    cases hx : x i
    · exact Or.inl ⟨by simpa [k, hx] using hi, rfl, rfl⟩
    · exact Or.inr ⟨by simpa [k, hx] using hi, rfl, rfl⟩

theorem pointActiveCircuit_gates_le (n : Nat) (right : Bool) (j wire : Nat) :
    (pointActiveCircuit n right j wire).gates ≤ n*(n+1)*(2*falseCountEqBound n+12) := by
  simp only [pointActiveCircuit, anyCircuit_gates, Circuit.gates_comp,
    Circuit.gates_fanout, Circuit.gates_or]
  have hs : (∑ p : Fin (n*(n+1)),
      ((pointCandidateCircuit n (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 false right j wire).gates +
      (pointCandidateCircuit n (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 true right j wire).gates + 3)) ≤
      n*(n+1)*(2*falseCountEqBound n+9) := by
    calc
      _ ≤ ∑ _p : Fin (n*(n+1)), (2*falseCountEqBound n+9) := by
        apply Finset.sum_le_sum
        intro p _
        have h0 := pointCandidateCircuit_gates_le n (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 false right j wire
        have h1 := pointCandidateCircuit_gates_le n (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 true right j wire
        omega
      _ = _ := by simp
  nlinarith

/-- Enumerate only n+1 possible total counts, each tested by a real counter. -/
def pointCountCaseCircuit (n : Nat) (guard : Fin (n+1) → Bool) : Circuit (n+2) 1 :=
  anyCircuit (KESelectorCircuit.zero n) (fun k =>
    guardedCircuit (KESelectorCircuit.zero n) (guard k) (falseCountEqCircuit n n k))

theorem pointCountCaseCircuit_eval {n : Nat} (guard : Fin (n+1) → Bool) (x : Fin n → Bool) :
    (pointCountCaseCircuit n guard).eval (KESelectorCircuit.pinned x) 0 =
      guard ⟨falseBefore x n, Nat.lt_succ_of_le (falseBefore_le x n)⟩ := by
  apply Bool.eq_iff_iff.mpr
  rw [pointCountCaseCircuit, anyCircuit_eval _ _ _ (KESelectorCircuit.pinned_zero x)]
  simp only [guardedCircuit_eval _ _ _ _ (KESelectorCircuit.pinned_zero x),
    falseCountEqCircuit_eval, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, he⟩
    have he' : k = ⟨falseBefore x n, Nat.lt_succ_of_le (falseBefore_le x n)⟩ := Fin.ext he.symm
    simpa [he'] using hk
  · intro h
    exact ⟨_, h, rfl⟩

theorem pointCountCaseCircuit_gates_le (n : Nat) (guard : Fin (n+1) → Bool) :
    (pointCountCaseCircuit n guard).gates ≤ (n+1)*(falseCountEqBound n+3) := by
  rw [pointCountCaseCircuit, anyCircuit_gates]
  have hs : (∑ k : Fin (n+1),
      (guardedCircuit (KESelectorCircuit.zero n) (guard k) (falseCountEqCircuit n n k)).gates) ≤
      (n+1)*falseCountEqBound n := by
    calc
      _ ≤ ∑ _k : Fin (n+1), falseCountEqBound n :=
        Finset.sum_le_sum (fun k _ => (guardedCircuit_gates_le _ _ _).trans (falseCountEqCircuit_gates_le n n k))
      _ = _ := by simp
  nlinarith

def pointSelectorCircuit (n : Nat) (right : Bool) (j wire : Nat) : Circuit (n+2) 1 :=
  ((pointActiveCircuit n right j wire).fanout
    (pointCountCaseCircuit n (fun k => decide (2*n+k.val ≤ j ∧ wire = pointOutputAddress n k.val)))).comp Circuit.or

theorem pointSelectorCircuit_eval {n : Nat} (right : Bool) (j wire : Nat) (x : Fin n → Bool) :
    (pointSelectorCircuit n right j wire).eval (KESelectorCircuit.pinned x) 0 =
      pointPaddedSelector x right j wire := by
  simp only [pointSelectorCircuit, Circuit.eval_comp, Circuit.eval_or, Circuit.eval_fanout]
  change ((pointActiveCircuit n right j wire).eval _ 0 || (pointCountCaseCircuit n _).eval _ 0) = _
  rw [pointActiveCircuit_eval, pointCountCaseCircuit_eval]
  rfl

def pointSelectorBound (n : Nat) : Nat :=
  n*(n+1)*(2*falseCountEqBound n+12) + (n+1)*(falseCountEqBound n+3) + 3

theorem pointSelectorCircuit_gates_le (n : Nat) (right : Bool) (j wire : Nat) :
    (pointSelectorCircuit n right j wire).gates ≤ pointSelectorBound n := by
  simp only [pointSelectorCircuit, Circuit.gates_comp, Circuit.gates_fanout, Circuit.gates_or]
  exact Nat.add_le_add_right (Nat.add_le_add (pointActiveCircuit_gates_le n right j wire)
    (pointCountCaseCircuit_gates_le _ _)) 3

/-- Fixed row-major flattening, identical to the universal code's Descriptor.bits. -/
def descriptorFamily {α : Type*} (n t : Nat)
    (left right : Fin t → Fin (wireCount n t) → α) (output : Fin (wireCount n t) → α) :
    Fin (descriptionBits n t) → α :=
  Fin.append (fun p => left (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
    (Fin.append (fun p => right (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) output)

def pointPinnedGenerator (n t : Nat) : Circuit (n+2) (descriptionBits (n+2) t) :=
  Circuit.bundle (descriptorFamily (n+2) t
    (fun j wire => pointSelectorCircuit n false j.val wire.val)
    (fun j wire => pointSelectorCircuit n true j.val wire.val)
    (fun wire => pointCountCaseCircuit n (fun k => decide (wire.val = pointOutputAddress n k.val))))

theorem pointPinnedGenerator_eval (n t : Nat) (x : Fin n → Bool) :
    (pointPinnedGenerator n t).eval (KESelectorCircuit.pinned x) = (pointDescriptor n t x).bits := by
  funext i
  rw [pointPinnedGenerator, Circuit.eval_bundle]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [descriptorFamily, Fin.append_left, pointSelectorCircuit_eval, pointDescriptor, Descriptor.bits]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [descriptorFamily, Fin.append_right, Fin.append_left,
        pointSelectorCircuit_eval, pointDescriptor, Descriptor.bits]
    · simp only [descriptorFamily, Fin.append_right, pointCountCaseCircuit_eval,
        pointDescriptor, Descriptor.bits]

theorem pointPinnedGenerator_gates_le (n t : Nat) :
    (pointPinnedGenerator n t).gates ≤ descriptionBits (n+2) t * pointSelectorBound n := by
  rw [pointPinnedGenerator, Circuit.gates_bundle]
  calc
    _ ≤ ∑ _i : Fin (descriptionBits (n+2) t), pointSelectorBound n := by
      apply Finset.sum_le_sum
      intro i _
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [descriptorFamily, Fin.append_left]
        exact pointSelectorCircuit_gates_le _ _ _ _
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
        · simp only [descriptorFamily, Fin.append_right, Fin.append_left]
          exact pointSelectorCircuit_gates_le _ _ _ _
        · simp only [descriptorFamily, Fin.append_right]
          exact (pointCountCaseCircuit_gates_le _ _).trans (by unfold pointSelectorBound; omega)
    _ = _ := by simp

/-- The seed is an existing unrestricted input bit; its value is irrelevant. -/
def pointGenerator (n t : Nat) (seed : Fin n) : Circuit n (descriptionBits (n+2) t) :=
  ((Circuit.select id).fanout (KESelectorCircuit.constants seed)).comp (pointPinnedGenerator n t)

theorem pointGenerator_eval (n t : Nat) (seed : Fin n) (x : Fin n → Bool) :
    (pointGenerator n t seed).eval x = (pointDescriptor n t x).bits := by
  simp only [pointGenerator, Circuit.eval_comp, Circuit.eval_fanout, Circuit.eval_select,
    Function.comp_id, KESelectorCircuit.constants_eval]
  exact pointPinnedGenerator_eval n t x

theorem pointGenerator_gates_le (n t : Nat) (seed : Fin n) :
    (pointGenerator n t seed).gates ≤ 3 + descriptionBits (n+2) t * pointSelectorBound n := by
  simp only [pointGenerator, Circuit.gates_comp, Circuit.gates_fanout,
    Circuit.gates_select, KESelectorCircuit.constants_gates, zero_add]
  exact Nat.add_le_add_left (pointPinnedGenerator_gates_le n t) 3

end NuSeal.SourceProgramSerialization
