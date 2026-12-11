import Theoretical.Transfer.Quantum.QuantumOracleBackendRelocation
import Theoretical.Transfer.Quantum.QuantumOracleBackendSequential
import MathlibImports

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Executable classical routing for finite quantum code

Copying a classical bit is implemented by two instructions from the fixed NAND
alphabet. Every additional branch is retained, with zero amplitude on the true
branch of a deterministic instruction. The theorems below account for the
actual instructions and preserve untouched classical wires and quantum data.
-/
namespace NuSeal.QuantumOracleBackend
open EncodedOracleDAG
open scoped BigOperators

namespace Routing

variable {c q : Nat}

/-- Two NANDs copy a bit, including the harmless case of a self-copy. -/
def copyBit (source destination : Fin c) : Code c q :=
  .cons ⟨.always, .nand source source destination⟩
    (.cons ⟨.always, .nand destination destination destination⟩ .nil)

def copyBitState (source destination : Fin c) (s : Configuration c q) :
    Configuration c q :=
  ⟨Function.update s.classical destination (s.classical source), s.quantum⟩

@[simp] theorem copyBit_length (source destination : Fin c) :
    (copyBit (q := q) source destination).length = 2 := rfl

@[simp] theorem copyBitState_classical_destination (source destination : Fin c)
    (s : Configuration c q) :
    (copyBitState source destination s).classical destination = s.classical source := by
  simp [copyBitState]

theorem copyBitState_classical_other (source destination wire : Fin c)
    (s : Configuration c q) (h : wire ≠ destination) :
    (copyBitState source destination s).classical wire = s.classical wire := by
  simp [copyBitState, h]

@[simp] theorem copyBitState_quantum (source destination : Fin c)
    (s : Configuration c q) :
    (copyBitState source destination s).quantum = s.quantum := rfl

theorem copyBit_run (source destination : Fin c) (s : Configuration c q)
    (path : (copyBit (q := q) source destination).Trace) :
    (copyBit source destination).run s path =
      deterministicBranch (copyBitState source destination s) (path.1 || path.2.1) := by
  rcases path with ⟨first, second, tail⟩
  cases first <;> cases second <;>
    simp [copyBit, Code.run, Instruction.branch, Guard.eval, Operation.branch,
      deterministicBranch, Configuration.zeroBranch, copyBitState,
      Function.update_idem]

theorem copyBit_run_classical (source destination : Fin c) (s : Configuration c q)
    (path : (copyBit (q := q) source destination).Trace) :
    ((copyBit source destination).run s path).classical =
      Function.update s.classical destination (s.classical source) := by
  rw [copyBit_run]
  cases path.1 || path.2.1 <;> rfl

/-- The expectation identity has no normalization premise and includes all
four traces of the two actual deterministic instructions. -/
theorem copyBit_weighted (source destination : Fin c) (s : Configuration c q)
    (test : Configuration c q → ℝ) :
    (∑ path : (copyBit (q := q) source destination).Trace,
      mass ((copyBit source destination).run s path).quantum *
        test ((copyBit source destination).run s path)) =
      mass s.quantum * test (copyBitState source destination s) := by
  change (∑ path : Bool × Bool × Unit, _) = _
  simp [Fintype.sum_prod_type, copyBit_run,
    deterministicBranch, Configuration.zeroBranch, copyBitState]

/-- Routing before any continuation is exact even on unnormalized states. -/
theorem copyBit_append_expectOutput (source destination : Fin c)
    (suffix : Code c q) (s : Configuration c q) (test : Configuration c q → ℝ) :
    ((copyBit source destination).append suffix).expectOutput s test =
      suffix.expectOutput (copyBitState source destination s) test := by
  rw [Code.expectOutput_append]
  change (∑ path : Bool × Bool × Unit, _) = _
  simp [Fintype.sum_prod_type, copyBit_run, deterministicBranch]

/-- A finite routing table is executable syntax: each entry emits two NANDs. -/
def copies : List (Fin c × Fin c) → Code c q
  | [] => .nil
  | (source, destination) :: rest =>
      (copyBit source destination).append (copies rest)

def copiesState : List (Fin c × Fin c) → Configuration c q → Configuration c q
  | [], s => s
  | (source, destination) :: rest, s =>
      copiesState rest (copyBitState source destination s)

@[simp] theorem copies_length (routes : List (Fin c × Fin c)) :
    (copies (q := q) routes).length = 2 * routes.length := by
  induction routes with
  | nil => rfl
  | cons route rest ih =>
      rcases route with ⟨source, destination⟩
      simp [copies, ih, Nat.mul_add, Nat.add_comm]

@[simp] theorem copiesState_quantum (routes : List (Fin c × Fin c))
    (s : Configuration c q) : (copiesState routes s).quantum = s.quantum := by
  induction routes generalizing s with
  | nil => rfl
  | cons route rest ih => exact ih _

theorem copiesState_classical_other (routes : List (Fin c × Fin c))
    (s : Configuration c q) (wire : Fin c)
    (h : ∀ route ∈ routes, wire ≠ route.2) :
    (copiesState routes s).classical wire = s.classical wire := by
  induction routes generalizing s with
  | nil => rfl
  | cons route rest ih =>
      rcases route with ⟨source, destination⟩
      rw [copiesState, ih _ (fun r hr => h r (List.mem_cons_of_mem _ hr))]
      exact copyBitState_classical_other source destination wire s
        (h _ (List.mem_cons_self))

/-- Distinct destinations and disjoint source/destination banks make every
entry read the original source value, regardless of the routing order. -/
theorem copiesState_classical_destination (routes : List (Fin c × Fin c))
    (s : Configuration c q)
    (unique : routes.Pairwise (fun left right => left.2 ≠ right.2))
    (separate : ∀ left ∈ routes, ∀ right ∈ routes, left.1 ≠ right.2)
    (route : Fin c × Fin c) (member : route ∈ routes) :
    (copiesState routes s).classical route.2 = s.classical route.1 := by
  induction routes generalizing s with
  | nil => simp at member
  | cons head rest ih =>
      rcases List.pairwise_cons.mp unique with ⟨hhead, hrest⟩
      rcases List.mem_cons.mp member with heq | hmem
      · subst route
        change (copiesState rest (copyBitState head.1 head.2 s)).classical head.2 = _
        rw [copiesState_classical_other rest _ head.2 hhead]
        exact copyBitState_classical_destination _ _ _
      · change (copiesState rest (copyBitState head.1 head.2 s)).classical route.2 = _
        rw [ih _ hrest
          (fun l hl r hr => separate l (List.mem_cons_of_mem _ hl)
            r (List.mem_cons_of_mem _ hr)) hmem]
        exact copyBitState_classical_other _ _ _ _
          (separate route (List.mem_cons_of_mem _ hmem) head List.mem_cons_self)

theorem copies_append_expectOutput (routes : List (Fin c × Fin c))
    (suffix : Code c q) (s : Configuration c q) (test : Configuration c q → ℝ) :
    ((copies routes).append suffix).expectOutput s test =
      suffix.expectOutput (copiesState routes s) test := by
  induction routes generalizing s with
  | nil => rfl
  | cons route rest ih =>
      rcases route with ⟨source, destination⟩
      change ((copyBit source destination).append ((copies rest).append suffix)).expectOutput
        s test = _
      rw [copyBit_append_expectOutput]
      exact ih _

/-- The entire classical routing table is materialized as a finite list. -/
def copyRegister {n : Nat} (source destination : Fin n → Fin c) : Code c q :=
  copies (List.ofFn (fun i => (source i, destination i)))

def copyRegisterState {n : Nat} (source destination : Fin n → Fin c)
    (s : Configuration c q) : Configuration c q :=
  copiesState (List.ofFn (fun i => (source i, destination i))) s

@[simp] theorem copyRegister_length {n : Nat} (source destination : Fin n → Fin c) :
    (copyRegister (q := q) source destination).length = 2 * n := by
  simp [copyRegister]

@[simp] theorem copyRegisterState_quantum {n : Nat} (source destination : Fin n → Fin c)
    (s : Configuration c q) : (copyRegisterState source destination s).quantum = s.quantum :=
  copiesState_quantum _ _

theorem copyRegisterState_classical_other {n : Nat} (source destination : Fin n → Fin c)
    (s : Configuration c q) (wire : Fin c) (h : ∀ i, wire ≠ destination i) :
    (copyRegisterState source destination s).classical wire = s.classical wire := by
  apply copiesState_classical_other
  intro route hr
  rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩
  exact h i

theorem copyRegisterState_classical_destination {n : Nat}
    (source : Fin n → Fin c) (destination : Fin n ↪ Fin c)
    (s : Configuration c q) (separate : ∀ i j, source i ≠ destination j) (i : Fin n) :
    (copyRegisterState source destination s).classical (destination i) =
      s.classical (source i) := by
  refine copiesState_classical_destination _ s ?_ ?_ (source i, destination i) ?_
  · apply List.pairwise_ofFn.mpr
    intro j k hjk heq
    exact (ne_of_lt hjk) (destination.injective heq)
  · intro left hl right hr
    rcases List.mem_ofFn.mp hl with ⟨j, rfl⟩
    rcases List.mem_ofFn.mp hr with ⟨k, rfl⟩
    exact separate j k
  · exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem copyRegister_append_expectOutput {n : Nat}
    (source destination : Fin n → Fin c) (suffix : Code c q)
    (s : Configuration c q) (test : Configuration c q → ℝ) :
    ((copyRegister source destination).append suffix).expectOutput s test =
      suffix.expectOutput (copyRegisterState source destination s) test :=
  copies_append_expectOutput _ _ _ _

/-- Classical restriction does not touch or encode quantum amplitudes. -/
def restrict {C : Nat} (wire : Fin c ↪ Fin C) (s : Configuration C q) :
    Configuration c q := ⟨fun i => s.classical (wire i), s.quantum⟩

@[simp] theorem restrict_quantum {C : Nat} (wire : Fin c ↪ Fin C)
    (s : Configuration C q) : (restrict wire s).quantum = s.quantum := rfl

@[simp] theorem restrict_deterministicBranch {C : Nat} (wire : Fin c ↪ Fin C)
    (s : Configuration C q) (result : Bool) :
    restrict wire (deterministicBranch s result) =
      deterministicBranch (restrict wire s) result := by
  cases result <;> rfl

@[simp] theorem gate_relabel_refl (g : Gate q) :
    g.relabel (Function.Embedding.refl _) = g := by
  cases g <;> rfl

theorem restrict_updated_classical {C : Nat} (wire : Fin c ↪ Fin C)
    (s : Bits C) (destination : Fin c) (value : Bool) :
    (fun i => Function.update s (wire destination) value (wire i)) =
      Function.update (fun i => s (wire i)) destination value := by
  funext i
  exact restrict_update wire _ s (fun _ => rfl) destination value i

@[simp] theorem restrict_operation_branch {C : Nat} (wire : Fin c ↪ Fin C)
    (op : Operation c q) (s : Configuration C q) (result : Bool) :
    restrict wire ((op.relabel wire (Function.Embedding.refl _)).branch s result) =
      op.branch (restrict wire s) result := by
  cases op <;> cases result <;>
    simp [Operation.relabel, Operation.branch, deterministicBranch,
      Configuration.zeroBranch, restrict, restrict_updated_classical]

/-- Two NANDs materialize the conjunction needed for guarded execution. -/
def andBits (left right destination : Fin c) : Code c q :=
  .cons ⟨.always, .nand left right destination⟩
    (.cons ⟨.always, .nand destination destination destination⟩ .nil)

def andBitsState (left right destination : Fin c) (s : Configuration c q) :
    Configuration c q :=
  ⟨Function.update s.classical destination (s.classical left && s.classical right), s.quantum⟩

@[simp] theorem andBits_length (left right destination : Fin c) :
    (andBits (q := q) left right destination).length = 2 := rfl

theorem andBits_run (left right destination : Fin c) (s : Configuration c q)
    (path : (andBits (q := q) left right destination).Trace) :
    (andBits left right destination).run s path =
      deterministicBranch (andBitsState left right destination s) (path.1 || path.2.1) := by
  rcases path with ⟨first, second, tail⟩
  cases first <;> cases second <;>
    simp [andBits, Code.run, Instruction.branch, Guard.eval, Operation.branch,
      deterministicBranch, Configuration.zeroBranch, andBitsState, Function.update_idem]

theorem andBits_append_expectOutput (left right destination : Fin c)
    (suffix : Code c q) (s : Configuration c q) (test : Configuration c q → ℝ) :
    ((andBits left right destination).append suffix).expectOutput s test =
      suffix.expectOutput (andBitsState left right destination s) test := by
  rw [Code.expectOutput_append]
  change (∑ path : Bool × Bool × Unit, _) = _
  simp [Fintype.sum_prod_type, andBits_run, deterministicBranch]

theorem restrict_andBitsState {C : Nat} (wire : Fin c ↪ Fin C)
    (left right scratch : Fin C) (s : Configuration C q)
    (outside : ∀ i, scratch ≠ wire i) :
    restrict wire (andBitsState left right scratch s) = restrict wire s := by
  unfold restrict andBitsState
  congr 1
  funext i
  exact Function.update_of_ne (Ne.symm (outside i)) _ _

/-- An old always-guard becomes the enable guard. An old bit-guard first
computes enable AND that bit in the dedicated scratch wire using two NANDs. -/
def guardInstruction {C : Nat} (wire : Fin c ↪ Fin C) (enable scratch : Fin C)
    (instruction : Instruction c q) : Code C q :=
  match instruction.guard with
  | .always => .cons ⟨.bit enable,
      instruction.operation.relabel wire (Function.Embedding.refl _)⟩ .nil
  | .bit condition =>
      (andBits enable (wire condition) scratch).append
        (.cons ⟨.bit scratch,
          instruction.operation.relabel wire (Function.Embedding.refl _)⟩ .nil)

def guardCode {C : Nat} (wire : Fin c ↪ Fin C) (enable scratch : Fin C) :
    Code c q → Code C q
  | .nil => .nil
  | .cons instruction rest =>
      (guardInstruction wire enable scratch instruction).append
        (guardCode wire enable scratch rest)

theorem guardInstruction_length_le {C : Nat} (wire : Fin c ↪ Fin C)
    (enable scratch : Fin C) (instruction : Instruction c q) :
    (guardInstruction wire enable scratch instruction).length ≤ 3 := by
  cases instruction with
  | mk guard operation => cases guard <;> simp [guardInstruction, Code.length, andBits_length]

theorem guardCode_length_le {C : Nat} (wire : Fin c ↪ Fin C)
    (enable scratch : Fin C) (code : Code c q) :
    (guardCode wire enable scratch code).length ≤ 3 * code.length := by
  induction code with
  | nil => rfl
  | cons instruction rest ih =>
      simp only [guardCode, Code.length_append, Code.length]
      have hi := guardInstruction_length_le wire enable scratch instruction
      omega

theorem guardedOperation_classical_outside {C : Nat} (wire : Fin c ↪ Fin C)
    (condition keep : Fin C) (op : Operation c q) (s : Configuration C q)
    (result : Bool) (outside : ∀ i, keep ≠ wire i) :
    ((⟨.bit condition, op.relabel wire (Function.Embedding.refl _)⟩ : Instruction C q).branch
      s result).classical keep = s.classical keep := by
  unfold Instruction.branch
  split
  · exact op.relabel_outside wire (Function.Embedding.refl _) s result keep outside
  · exact congrFun (deterministicBranch_classical s result) keep

theorem restrict_guardedOperation_branch {C : Nat} (wire : Fin c ↪ Fin C)
    (condition : Fin C) (op : Operation c q) (s : Configuration C q) (result : Bool) :
    restrict wire
        ((⟨.bit condition, op.relabel wire (Function.Embedding.refl _)⟩ : Instruction C q).branch
          s result) =
      if s.classical condition then op.branch (restrict wire s) result
      else deterministicBranch (restrict wire s) result := by
  cases h : s.classical condition <;>
    simp [Instruction.branch, Guard.eval, h, restrict_operation_branch]

/-- A compiled guarded instruction can precede any actual suffix. Its two
preparatory NANDs disappear only through their proved zero-branch semantics. -/
theorem guardInstruction_append_continuation {C : Nat} (wire : Fin c ↪ Fin C)
    (enable scratch : Fin C) (instruction : Instruction c q) (suffix : Code C q)
    (s : Configuration C q) (test : Configuration C q → ℝ)
    (continuation : Bool → Configuration c q → ℝ)
    (enableOutside : ∀ i, enable ≠ wire i) (scratchOutside : ∀ i, scratch ≠ wire i)
    (distinct : enable ≠ scratch)
    (suffixLaw : ∀ t, suffix.expectOutput t test =
      continuation (t.classical enable) (restrict wire t)) :
    ((guardInstruction wire enable scratch instruction).append suffix).expectOutput s test =
      ∑ result : Bool, continuation (s.classical enable)
        (if s.classical enable then instruction.branch (restrict wire s) result
          else deterministicBranch (restrict wire s) result) := by
  rcases instruction with ⟨guard, operation⟩
  cases guard with
  | always =>
      change (Code.cons ⟨.bit enable, operation.relabel wire (Function.Embedding.refl _)⟩
        suffix).expectOutput s test = _
      rw [Code.expectOutput_cons]
      apply Finset.sum_congr rfl
      intro result _
      rw [suffixLaw, guardedOperation_classical_outside wire enable enable operation s
        result enableOutside, restrict_guardedOperation_branch]
      cases h : s.classical enable <;> simp [Instruction.branch, Guard.eval]
  | bit condition =>
      change ((andBits enable (wire condition) scratch).append
        (.cons ⟨.bit scratch, operation.relabel wire (Function.Embedding.refl _)⟩ suffix)).expectOutput
        s test = _
      rw [andBits_append_expectOutput, Code.expectOutput_cons]
      apply Finset.sum_congr rfl
      intro result _
      rw [suffixLaw, guardedOperation_classical_outside wire scratch enable operation _
        result enableOutside, restrict_guardedOperation_branch,
        restrict_andBitsState wire enable (wire condition) scratch s scratchOutside]
      have he : (andBitsState enable (wire condition) scratch s).classical enable =
          s.classical enable := by simp [andBitsState, distinct]
      have hs : (andBitsState enable (wire condition) scratch s).classical scratch =
          (s.classical enable && s.classical (wire condition)) := by simp [andBitsState]
      rw [he, hs]
      cases heval : s.classical enable <;> cases hcondition : s.classical (wire condition) <;>
        simp [Instruction.branch, Guard.eval, restrict, hcondition]

/-- The compiler executes exactly the original branch law when enabled and
the identity law when disabled. Only the dedicated scratch wire is hidden. -/
theorem guardCode_expectOutput {C : Nat} (wire : Fin c ↪ Fin C)
    (enable scratch : Fin C) (code : Code c q) (s : Configuration C q)
    (test : Configuration c q → ℝ)
    (enableOutside : ∀ i, enable ≠ wire i) (scratchOutside : ∀ i, scratch ≠ wire i)
    (distinct : enable ≠ scratch) :
    (guardCode wire enable scratch code).expectOutput s (fun t => test (restrict wire t)) =
      if s.classical enable then code.expectOutput (restrict wire s) test
      else mass s.quantum * test (restrict wire s) := by
  induction code generalizing s with
  | nil => simp [guardCode]
  | cons instruction rest ih =>
      rw [guardCode, guardInstruction_append_continuation wire enable scratch instruction
        (guardCode wire enable scratch rest) s (fun t => test (restrict wire t))
        (fun enabled t => if enabled then rest.expectOutput t test
          else mass t.quantum * test t) enableOutside scratchOutside distinct ih]
      cases he : s.classical enable
      · simp [deterministicBranch, Configuration.zeroBranch]
      · simp only [↓reduceIte]
        exact (Code.expectOutput_cons instruction rest (restrict wire s) test).symm

theorem append_classical_other (first second : Code c q) (wire : Fin c)
    (preservesFirst : ∀ s path, (first.run s path).classical wire = s.classical wire)
    (preservesSecond : ∀ s path, (second.run s path).classical wire = s.classical wire)
    (s : Configuration c q) (path : (first.append second).Trace) :
    ((first.append second).run s path).classical wire = s.classical wire := by
  obtain ⟨⟨beforePath, afterPath⟩, rfl⟩ := (first.traceAppendEquiv second).surjective path
  rw [Code.run_append, preservesSecond, preservesFirst]

theorem guardInstruction_classical_other {C : Nat} (wire : Fin c ↪ Fin C)
    (enable scratch keep : Fin C) (instruction : Instruction c q)
    (s : Configuration C q) (path : (guardInstruction wire enable scratch instruction).Trace)
    (outside : ∀ i, keep ≠ wire i) (notScratch : keep ≠ scratch) :
    ((guardInstruction wire enable scratch instruction).run s path).classical keep =
      s.classical keep := by
  rcases instruction with ⟨guard, operation⟩
  cases guard with
  | always =>
      exact guardedOperation_classical_outside wire enable keep operation s path.1 outside
  | bit condition =>
      rcases path with ⟨first, second, result, tail⟩
      change ((⟨.bit scratch, operation.relabel wire (Function.Embedding.refl _)⟩ :
        Instruction C q).branch
          ((andBits enable (wire condition) scratch).run s (first, second, ())) result).classical
        keep = _
      rw [guardedOperation_classical_outside wire scratch keep operation _ result outside,
        andBits_run]
      simp [deterministicBranch_classical, andBitsState, notScratch]

/-- Every branch preserves every classical wire outside the old program and
the scratch wire, including the enable wire under the separation premises. -/
theorem guardCode_classical_other {C : Nat} (wire : Fin c ↪ Fin C)
    (enable scratch keep : Fin C) (code : Code c q)
    (s : Configuration C q) (path : (guardCode wire enable scratch code).Trace)
    (outside : ∀ i, keep ≠ wire i) (notScratch : keep ≠ scratch) :
    ((guardCode wire enable scratch code).run s path).classical keep = s.classical keep := by
  induction code generalizing s with
  | nil => rfl
  | cons instruction rest ih =>
      exact append_classical_other _ _ keep
        (fun t p => guardInstruction_classical_other wire enable scratch keep instruction
          t p outside notScratch)
        (fun t p => ih t p) s path

/-- Masked routing emits two NANDs per output, ensuring disabled outputs are
false even when an original primitive returns one of its input wires. -/
def maskedCopies (enable : Fin c) : List (Fin c × Fin c) → Code c q
  | [] => .nil
  | (source, destination) :: rest =>
      (andBits enable source destination).append (maskedCopies enable rest)

def maskedCopiesState (enable : Fin c) : List (Fin c × Fin c) →
    Configuration c q → Configuration c q
  | [], s => s
  | (source, destination) :: rest, s =>
      maskedCopiesState enable rest (andBitsState enable source destination s)

@[simp] theorem maskedCopies_length (enable : Fin c) (routes : List (Fin c × Fin c)) :
    (maskedCopies (q := q) enable routes).length = 2 * routes.length := by
  induction routes with
  | nil => rfl
  | cons route rest ih =>
      rcases route with ⟨source, destination⟩
      simp [maskedCopies, ih, Nat.mul_add, Nat.add_comm]

@[simp] theorem maskedCopiesState_quantum (enable : Fin c)
    (routes : List (Fin c × Fin c)) (s : Configuration c q) :
    (maskedCopiesState enable routes s).quantum = s.quantum := by
  induction routes generalizing s with
  | nil => rfl
  | cons route rest ih => exact ih _

theorem maskedCopiesState_classical_other (enable : Fin c)
    (routes : List (Fin c × Fin c)) (s : Configuration c q) (wire : Fin c)
    (outside : ∀ route ∈ routes, wire ≠ route.2) :
    (maskedCopiesState enable routes s).classical wire = s.classical wire := by
  induction routes generalizing s with
  | nil => rfl
  | cons route rest ih =>
      rcases route with ⟨source, destination⟩
      rw [maskedCopiesState, ih _ (fun r hr => outside r (List.mem_cons_of_mem _ hr))]
      simp [andBitsState, outside _ List.mem_cons_self]

theorem maskedCopiesState_classical_destination (enable : Fin c)
    (routes : List (Fin c × Fin c)) (s : Configuration c q)
    (unique : routes.Pairwise (fun left right => left.2 ≠ right.2))
    (separate : ∀ left ∈ routes, ∀ right ∈ routes, left.1 ≠ right.2)
    (enableOutside : ∀ route ∈ routes, enable ≠ route.2)
    (route : Fin c × Fin c) (member : route ∈ routes) :
    (maskedCopiesState enable routes s).classical route.2 =
      (s.classical enable && s.classical route.1) := by
  induction routes generalizing s with
  | nil => simp at member
  | cons head rest ih =>
      rcases List.pairwise_cons.mp unique with ⟨hhead, hrest⟩
      rcases List.mem_cons.mp member with heq | hmem
      · subst route
        change (maskedCopiesState enable rest (andBitsState enable head.1 head.2 s)).classical
          head.2 = _
        rw [maskedCopiesState_classical_other enable rest _ head.2 hhead]
        simp [andBitsState]
      · change (maskedCopiesState enable rest (andBitsState enable head.1 head.2 s)).classical
          route.2 = _
        rw [ih _ hrest
          (fun l hl r hr => separate l (List.mem_cons_of_mem _ hl)
            r (List.mem_cons_of_mem _ hr))
          (fun r hr => enableOutside r (List.mem_cons_of_mem _ hr)) hmem]
        simp [andBitsState, enableOutside head List.mem_cons_self,
          separate route (List.mem_cons_of_mem _ hmem) head List.mem_cons_self]

theorem maskedCopies_append_expectOutput (enable : Fin c)
    (routes : List (Fin c × Fin c)) (suffix : Code c q) (s : Configuration c q)
    (test : Configuration c q → ℝ) :
    ((maskedCopies enable routes).append suffix).expectOutput s test =
      suffix.expectOutput (maskedCopiesState enable routes s) test := by
  induction routes generalizing s with
  | nil => rfl
  | cons route rest ih =>
      rcases route with ⟨source, destination⟩
      change ((andBits enable source destination).append
        ((maskedCopies enable rest).append suffix)).expectOutput s test = _
      rw [andBits_append_expectOutput]
      exact ih _

def maskRegister {n : Nat} (enable : Fin c) (source destination : Fin n → Fin c) :
    Code c q := maskedCopies enable (List.ofFn (fun i => (source i, destination i)))

def maskRegisterState {n : Nat} (enable : Fin c) (source destination : Fin n → Fin c)
    (s : Configuration c q) : Configuration c q :=
  maskedCopiesState enable (List.ofFn (fun i => (source i, destination i))) s

@[simp] theorem maskRegister_length {n : Nat} (enable : Fin c)
    (source destination : Fin n → Fin c) :
    (maskRegister (q := q) enable source destination).length = 2 * n := by
  simp [maskRegister]

@[simp] theorem maskRegisterState_quantum {n : Nat} (enable : Fin c)
    (source destination : Fin n → Fin c) (s : Configuration c q) :
    (maskRegisterState enable source destination s).quantum = s.quantum :=
  maskedCopiesState_quantum _ _ _

theorem maskRegisterState_classical_other {n : Nat} (enable : Fin c)
    (source destination : Fin n → Fin c) (s : Configuration c q) (wire : Fin c)
    (outside : ∀ i, wire ≠ destination i) :
    (maskRegisterState enable source destination s).classical wire = s.classical wire := by
  apply maskedCopiesState_classical_other
  intro route hr
  rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩
  exact outside i

theorem maskRegisterState_classical_destination {n : Nat} (enable : Fin c)
    (source : Fin n → Fin c) (destination : Fin n ↪ Fin c) (s : Configuration c q)
    (separate : ∀ i j, source i ≠ destination j) (enableOutside : ∀ i, enable ≠ destination i)
    (i : Fin n) :
    (maskRegisterState enable source destination s).classical (destination i) =
      (s.classical enable && s.classical (source i)) := by
  refine maskedCopiesState_classical_destination enable _ s ?_ ?_ ?_
    (source i, destination i) ?_
  · apply List.pairwise_ofFn.mpr
    intro j k hjk heq
    exact (ne_of_lt hjk) (destination.injective heq)
  · intro left hl right hr
    rcases List.mem_ofFn.mp hl with ⟨j, rfl⟩
    rcases List.mem_ofFn.mp hr with ⟨k, rfl⟩
    exact separate j k
  · intro route hr
    rcases List.mem_ofFn.mp hr with ⟨j, rfl⟩
    exact enableOutside j
  · exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem maskRegister_append_expectOutput {n : Nat} (enable : Fin c)
    (source destination : Fin n → Fin c) (suffix : Code c q)
    (s : Configuration c q) (test : Configuration c q → ℝ) :
    ((maskRegister enable source destination).append suffix).expectOutput s test =
      suffix.expectOutput (maskRegisterState enable source destination s) test :=
  maskedCopies_append_expectOutput _ _ _ _ _

end Routing

/-- Relocating a complete program multiplies classical expectations by the
spectator's mass, while all classical observations use the embedded wires. -/
theorem Code.expectClassical_relabel {c C q Q : Nat} {R : Type} [Fintype R]
    (wire : Fin c ↪ Fin C) (frame : Frame q Q R) (spectator : R → ℂ)
    (code : Code c q) (small : Configuration c q) (large : Configuration C Q)
    (framed : Framed wire frame spectator small large) (test : Bits c → ℝ) :
    (code.relabel wire frame.wire).expectClassical large
        (fun classical => test (fun i => classical (wire i))) =
      code.expectClassical small test * (∑ r, Complex.normSq (spectator r)) := by
  unfold Code.expectClassical Code.expectOutput
  rw [← Equiv.sum_comp (code.traceRelabelEquiv wire frame.wire)]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro path _
  have hc : (fun i => ((code.relabel wire frame.wire).run large
      (code.traceRelabelEquiv wire frame.wire path)).classical (wire i)) =
      (code.run small path).classical :=
    funext (code.run_relabel wire frame spectator small large framed path).1
  dsimp only
  rw [hc, code.relocated_branch_mass wire frame spectator small large framed path]
  ring

end NuSeal.QuantumOracleBackend

#print axioms NuSeal.QuantumOracleBackend.Routing.copyBit_run
#print axioms NuSeal.QuantumOracleBackend.Routing.copyRegister_append_expectOutput
#print axioms NuSeal.QuantumOracleBackend.Routing.copyRegisterState_classical_destination
#print axioms NuSeal.QuantumOracleBackend.Routing.guardCode_expectOutput
#print axioms NuSeal.QuantumOracleBackend.Routing.guardCode_length_le
#print axioms NuSeal.QuantumOracleBackend.Routing.guardCode_classical_other
#print axioms NuSeal.QuantumOracleBackend.Routing.maskRegister_append_expectOutput
#print axioms NuSeal.QuantumOracleBackend.Routing.maskRegisterState_classical_destination
#print axioms NuSeal.QuantumOracleBackend.Code.expectClassical_relabel
