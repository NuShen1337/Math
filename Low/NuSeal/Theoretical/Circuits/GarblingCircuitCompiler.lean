import Theoretical.Circuits.GarblingCircuitVerifier
import Theoretical.Circuits.UniversalNandCoverage

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Equal-capacity executable garbling code

An executable is a typed vector of ordinary padded NAND codes, one for every
encoded result bit. Its size counts all stored gates, including duplicated
output DAGs and dead padding. No runtime or serialization certificates are
postulated. This is a concrete representation class, not a conversion of
arbitrary semantic cryptographic algorithms to machines.
-/
set_option maxHeartbeats 2000000
namespace NuSeal.GarblingCircuit
open NandArithmetic Garbling UniversalNand Compiler
open scoped BigOperators

abbrev Executable (a r k o fg cg : Nat) :=
  Fin (1+o) → Code (a*(1+r)+2) (gateCapacity a k o fg cg)

/-- Actual total NAND slots stored by the executable vector. -/
def capacity (a k o fg cg : Nat) := (1+o)*gateCapacity a k o fg cg

def castCode {n t u : Nat} (h : t = u) (c : Code n t) : Code n u := h ▸ c

@[simp] theorem castCode_eval {n t u : Nat} (h : t = u) (c : Code n t) (x : Bits n) :
    (castCode h c).eval x = c.eval x := by cases h; rfl

/-- Conversion and dead-gate padding retain each explicit output wire. -/
def compile {a r k o fg cg : Nat} (f : Bounded (1+r) k fg) (p : Syntax a r k o cg) :
    Executable a r k o fg cg := fun i =>
  let c := programCircuit f p
  castCode (Nat.add_sub_of_le (programCircuit_gates_le f p))
    ((Code.ofProgram c.program (c.output i)).pad (gateCapacity a k o fg cg - c.gates))

@[simp] theorem compile_eval {a r k o fg cg : Nat} (f : Bounded (1+r) k fg)
    (p : Syntax a r k o cg) (x : Bits (a*(1+r)+2)) (i : Fin (1+o)) :
    (compile f p i).eval x = (programCircuit f p).eval x i := by
  simp only [compile, castCode_eval, Code.pad_eval, Code.ofProgram_eval]
  rfl

/-- The actual padded output bits, before any decoder, canonically encode semantics. -/
theorem compile_eval_encoded {a r k o fg cg : Nat} (f : Bounded (1+r) k fg)
    (p : Syntax a r k o cg) (x : Raw a r) :
    (fun i => (compile f p i).eval (pinned x)) =
      encodeOutput (p.eval (first f) evaluate parse x) := by
  simp only [compile_eval]
  exact programCircuit_encoded f p x

/-- The only execution input is the exact raw label word. Constants are supplied internally. -/
def run {a r k o fg cg : Nat} (c : Executable a r k o fg cg) (x : Raw a r) : Option (Bits o) :=
  decodeOutput (fun i => (c i).eval (pinned x))

@[simp] theorem compile_run {a r k o fg cg : Nat} (f : Bounded (1+r) k fg)
    (p : Syntax a r k o cg) : run (compile f p) = p.eval (first f) evaluate parse := by
  funext x
  simp only [run, compile_eval]
  exact programCircuit_eval f p x

/-- No declared or promised size: this folds the actual finite DAG gate counts. -/
def size {a r k o fg cg : Nat} (c : Executable a r k o fg cg) : Nat :=
  ∑ i, (c i).program.gates

@[simp] theorem executable_size {a r k o fg cg : Nat} (c : Executable a r k o fg cg) :
    size c = capacity a k o fg cg := by simp [size, capacity]

/-- Both PaddedCompiler obligations are discharged by concrete NAND theorems. -/
def compiler {a r k o fg cg : Nat} (f : Bounded (1+r) k fg) :
    PaddedCompiler (first f) (evaluate (a := a) (o := o) (cg := cg)) parse
      (Executable a r k o fg cg) (capacity a k o fg cg) where
  compile := compile f
  run := run
  size := size
  correct := compile_run f
  padded p := executable_size (compile f p)

/-- The two branch instances have equal measured size, regardless of all secret data. -/
theorem compile_equal_size {a r k o fg cg : Nat} (f : Bounded (1+r) k fg)
    (p q : Syntax a r k o cg) : size (compile f p) = size (compile f q) := by simp

abbrev perOutputLength (a r k o fg cg : Nat) :=
  descriptionBits (a*(1+r)+2) (gateCapacity a k o fg cg)

def descriptionLength (a r k o fg cg : Nat) := (1+o)*perOutputLength a r k o fg cg

/-- A flat, fixed-width, public-length Boolean serialization of the full executable. -/
def description {a r k o fg cg : Nat} (c : Executable a r k o fg cg) :
    Bits (descriptionLength a r k o fg cg) := fun p =>
  (c (finProdFinEquiv.symm p).1).serialize.bits (finProdFinEquiv.symm p).2

/-- Slice the serialized vector at its public output coordinate. -/
def descriptionPart {a r k o fg cg : Nat} (d : Bits (descriptionLength a r k o fg cg))
    (i : Fin (1+o)) : Bits (perOutputLength a r k o fg cg) :=
  fun j => d (finProdFinEquiv (i,j))

@[simp] theorem descriptionPart_description {a r k o fg cg : Nat}
    (c : Executable a r k o fg cg) (i : Fin (1+o)) :
    descriptionPart (description c) i = (c i).serialize.bits := by
  funext j
  simp [descriptionPart, description]

/-- Both the serialized circuit and universal evaluator use the same internal
false/true pair. No second external constant bundle is introduced. -/
def sharedConstantMap {s n : Nat} : Fin (s+((n+2)+2)) → Fin (s+(n+2)) :=
  Fin.addCases descriptorSlot
    (Fin.addCases (fun i => i.natAdd s) (fun i => (i.natAdd n).natAdd s))

theorem evaluatorInputs_shared {s n : Nat} (desc : Bits s) (x : Bits n) :
    evaluatorInputs desc x ∘ sharedConstantMap = evaluatorInputs desc (pinned x) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [sharedConstantMap, evaluatorInputs, descriptorSlot]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
      simp [sharedConstantMap, evaluatorInputs, pinned]

/-- A public, fixed-topology NAND graph with exactly one shared constant pair. -/
def descriptorGraph (n t : Nat) : Circuit (descriptionBits (n+2) t+(n+2)) 1 :=
  (universalCircuit (n+2) t).relabel sharedConstantMap

theorem descriptorGraph_eval (n t : Nat) (desc : Bits (descriptionBits (n+2) t)) (x : Bits n) :
    (descriptorGraph n t).eval (evaluatorInputs desc x) 0 =
      (graph (n+2) t).eval desc (pinned x) := by
  rw [descriptorGraph, Circuit.eval_relabel, evaluatorInputs_shared]
  rfl

/-- Sharing pins adds no gates to the standard polynomial universal evaluator. -/
theorem descriptorGraph_gates_le (n t : Nat) :
    (descriptorGraph n t).gates ≤
      t*(6*(n+2+t)^2+16*(n+2+t)+5)+(3*(n+2+t)^2+8*(n+2+t)+4) := by
  rw [descriptorGraph, Circuit.gates_relabel]
  exact universalCircuit_gates (n+2) t

/-- Total fixed-topology universal evaluation of every serialized coordinate. -/
def runDescription {a r k o fg cg : Nat}
    (d : Bits (descriptionLength a r k o fg cg)) (x : Raw a r) : Option (Bits o) :=
  decodeOutput (fun i =>
    (descriptorGraph (a*(1+r)) (gateCapacity a k o fg cg)).eval
      (evaluatorInputs (descriptionPart d i) x) 0)

@[simp] theorem description_run {a r k o fg cg : Nat}
    (c : Executable a r k o fg cg) : runDescription (description c) = run c := by
  funext x
  simp only [runDescription, descriptorGraph_eval, descriptionPart_description, graph_serialize_eval, run]

/-- Serialization plus the common universal evaluator preserves all-input semantics. -/
theorem compile_description_correct {a r k o fg cg : Nat} (f : Bounded (1+r) k fg)
    (p : Syntax a r k o cg) :
    runDescription (description (compile f p)) = p.eval (first f) evaluate parse := by
  rw [description_run, compile_run]

/-- The serialized descriptor computes the same complete canonical output vector,
using only the raw label word and one internally shared constant pair. -/
theorem compile_description_encoded {a r k o fg cg : Nat} (f : Bounded (1+r) k fg)
    (p : Syntax a r k o cg) (x : Raw a r) :
    (fun i => (descriptorGraph (a*(1+r)) (gateCapacity a k o fg cg)).eval
      (evaluatorInputs (descriptionPart (description (compile f p)) i) x) 0) =
      encodeOutput (p.eval (first f) evaluate parse x) := by
  simp only [descriptorGraph_eval, descriptionPart_description, graph_serialize_eval]
  exact compile_eval_encoded f p x

/-- Explicit polynomial total gate count, including every duplicated output DAG. -/
theorem capacity_polynomial (a k o fg cg : Nat) :
    capacity a k o fg cg = (1+o)*(a*k*(fg+16)+9*a+cg+2*o) := rfl

/-- The complete flat descriptor has polynomial public length. -/
theorem descriptionLength_polynomial (a r k o fg cg : Nat) :
    descriptionLength a r k o fg cg = (1+o)*(2*(a*k*(fg+16)+9*a+cg+2*o)+1)*
      (a*(1+r)+2+(a*k*(fg+16)+9*a+cg+2*o)) := by
  unfold descriptionLength perOutputLength
  rw [descriptionBits_polynomial]
  unfold gateCapacity
  ring

/-- The acceptance flag keeps an empty successful output separate from rejection. -/
theorem empty_output_success : decodeOutput (o := 0) (fun _ => true) = some (fun i => Fin.elim0 i) := by
  simp [decodeOutput]
  exact Subsingleton.elim _ _

theorem empty_output_rejection : decodeOutput (o := 0) (fun _ => false) = none := by
  simp [decodeOutput]

/-- Length-checked external boundary; malformed lengths reject before interpretation. -/
def parseList {a r : Nat} (xs : List Bool) : Option (Raw a r) :=
  if h : xs.length = a*(1+r) then some (fun i => xs.get ⟨i.val, by simp [h]⟩)
  else none

@[simp] theorem parseList_wrong_length {a r : Nat} (xs : List Bool)
    (h : xs.length ≠ a*(1+r)) : parseList (a := a) (r := r) xs = none := by
  simp [parseList, h]

@[simp] theorem parseList_ofFn {a r : Nat} (x : Raw a r) :
    parseList (List.ofFn x) = some x := by
  simp [parseList]

/-- Exact fixed-width semantics behind a total variable-length byte-list boundary. -/
def runList {a r k o fg cg : Nat} (c : Executable a r k o fg cg) (xs : List Bool) : Option (Bits o) :=
  (parseList xs).bind (run c)

@[simp] theorem runList_ofFn {a r k o fg cg : Nat} (c : Executable a r k o fg cg) (x : Raw a r) :
    runList c (List.ofFn x) = run c x := by simp [runList]

@[simp] theorem runList_wrong_length {a r k o fg cg : Nat} (c : Executable a r k o fg cg)
    (xs : List Bool) (h : xs.length ≠ a*(1+r)) : runList c xs = none := by
  simp [runList, parseList_wrong_length xs h]

end NuSeal.GarblingCircuit
