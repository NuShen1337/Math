import Theoretical.Circuits.GarblingCircuitOption
import Theoretical.Source.SourceProgramSerializationTemplate

set_option backward.isDefEq.respectTransparency false

/-!
# Literal garbling-code templates with physical data tests

The two public primitive graphs are fixed before receiving any secret data.
Every data-dependent graph choice is made by an ordinary NAND test. In the
guard branch, receiver images are computed by the supplied first-message DAG.
The result test is itself a public circuit; it may be the actual C_KE graph.
-/
namespace NuSeal.GCProgramSerialization
open NandArithmetic GarblingCircuit SourceProgramSerialization

/-- Public input routing and public computation, never semantic callbacks. -/
structure Controls (data a r k : Nat) where
  branch : Circuit data 1
  mask : Fin a → Circuit data 1
  images : Fin a → Bool → Fin k → Circuit data 1
  tags : Fin a → Circuit data 1
  selected : Fin a → Circuit data r
  result : Circuit data 2

namespace Controls

def program {data a r k cg : Nat} (d : Controls data a r k)
    (c : OptionCircuit a cg) (x : Bits data) : OptionSyntax a r k cg :=
  if d.branch.eval x 0 then
    .image c (fun i => (d.mask i).eval x 0) (fun i b j => (d.images i b j).eval x 0)
  else .guard (KESelectorCircuit.parseOutput (d.result.eval x))
    (fun i => (d.tags i).eval x 0) (fun i => (d.selected i).eval x)

/-- This graph really evaluates f(false, selected tape) on ordinary input bits. -/
def selectedImage {data a r k fg : Nat} (d : Controls data a r k)
    (seed : Fin data) (f : Bounded (1+r) k fg) (i : Fin a) : Circuit data k :=
  (((KESelectorCircuit.constants seed).mapOutput (fun _ : Fin 1 => (0 : Fin 2))).fanout
    (d.selected i)).comp f.val

@[simp] theorem selectedImage_eval {data a r k fg : Nat} (d : Controls data a r k)
    (seed : Fin data) (f : Bounded (1+r) k fg) (i : Fin a) (x : Bits data) :
    (d.selectedImage seed f i).eval x = first f false ((d.selected i).eval x) := by
  simp [selectedImage, first, Function.comp_def]

@[simp] theorem selectedImage_gates {data a r k fg : Nat} (d : Controls data a r k)
    (seed : Fin data) (f : Bounded (1+r) k fg) (i : Fin a) :
    (d.selectedImage seed f i).gates = 3+(d.selected i).gates+f.val.gates := by
  simp [selectedImage]

end Controls

/-- Choosing the actual constant pin preserves its zero-gate source syntax. -/
def constantBit {data n : Nat} (test : Circuit data 1) : Template data (n+2) 1 :=
  .choose test (.fixed (constant (fun _ => true))) (.fixed (constant (fun _ => false)))

@[simp] theorem constantBit_exact {data n : Nat} (test : Circuit data 1) (x : Bits data) :
    (constantBit (n := n) test).evalTemplate x = constant (fun _ => test.eval x 0) := by
  simp only [constantBit, Template.evalTemplate]
  cases test.eval x 0 <;> rfl

def equalTemplate {data n : Nat} (p q : Template data n 1) : Template data n 1 :=
  ((p.fanout q).comp (.fixed Circuit.xor)).comp (.fixed Circuit.not)

@[simp] theorem equalTemplate_exact {data n : Nat} (p q : Template data n 1) (x : Bits data) :
    (equalTemplate p q).evalTemplate x = equalBit (p.evalTemplate x) (q.evalTemplate x) := rfl

def chooseTemplate {data n : Nat} (s p q : Template data n 1) : Template data n 1 :=
  (s.fanout (p.fanout q)).comp (.fixed Circuit.mux)

@[simp] theorem chooseTemplate_exact {data n : Nat} (s p q : Template data n 1) (x : Bits data) :
    (chooseTemplate s p q).evalTemplate x = chooseBit (s.evalTemplate x)
      (p.evalTemplate x) (q.evalTemplate x) := rfl

/-- This keeps the original mask-dependent optional NOT gate. -/
def bitTemplate {data a r : Nat} (test : Circuit data 1) (i : Fin a) :
    Template data (a*(1+r)+2) 1 :=
  .choose test (.fixed ((tagCircuit i).comp Circuit.not)) (.fixed (tagCircuit i))

@[simp] theorem bitTemplate_exact {data a r : Nat} (tests : Fin a → Circuit data 1)
    (i : Fin a) (x : Bits data) :
    (bitTemplate (r := r) (tests i) i).evalTemplate x =
      bitCircuit (fun j => (tests j).eval x 0) i := rfl

def imageTemplate {data a r k fg : Nat} (d : Controls data a r k)
    (f : Bounded (1+r) k fg) : Template data (a*(1+r)+2) 1 :=
  .all (pin true) (fun i => .all (pin true) (fun j =>
    equalTemplate (.fixed ((firstCircuit f i).mapOutput (fun _ => j)))
      (chooseTemplate (bitTemplate (d.mask i) i)
        (constantBit (d.images i true j)) (constantBit (d.images i false j)))))

@[simp] theorem imageTemplate_exact {data a r k fg : Nat} (d : Controls data a r k)
    (f : Bounded (1+r) k fg) (x : Bits data) :
    (imageTemplate d f).evalTemplate x =
      imageCheck f (fun i => (d.mask i).eval x 0) (fun i b j => (d.images i b j).eval x 0) := by
  simp [imageTemplate, imageCheck, Template.evalTemplate]
  rfl

def guardTemplate {data a r k fg : Nat} (d : Controls data a r k)
    (seed : Fin data) (f : Bounded (1+r) k fg) : Template data (a*(1+r)+2) 1 :=
  .all (pin true) (fun i =>
    ((equalTemplate (.fixed (tagCircuit i)) (constantBit (d.tags i))).fanout
      (.all (pin true) (fun j =>
        equalTemplate (.fixed ((firstCircuit f i).mapOutput (fun _ => j)))
          (constantBit ((d.selectedImage seed f i).mapOutput (fun _ => j)))))).comp
      (.fixed Circuit.and))

@[simp] theorem guardTemplate_exact {data a r k fg : Nat} (d : Controls data a r k)
    (seed : Fin data) (f : Bounded (1+r) k fg) (x : Bits data) :
    (guardTemplate d seed f).evalTemplate x =
      guardCheck f (fun i => (d.tags i).eval x 0) (fun i => (d.selected i).eval x) := by
  simp [guardTemplate, guardCheck, Template.evalTemplate]
  rfl

/-- Only three fixed constants occur: no table of secret result assignments. -/
def resultTemplate {data n : Nat} (result : Circuit data 2) : Template data (n+2) 2 :=
  .choose (result.mapOutput (fun _ => 0))
    (.choose (result.mapOutput (fun _ => 1))
      (.fixed (constant (KESelectorCircuit.encodeOutput (some true))))
      (.fixed (constant (KESelectorCircuit.encodeOutput (some false)))))
    (.fixed (constant (KESelectorCircuit.encodeOutput none)))

@[simp] theorem resultTemplate_exact {data n : Nat} (result : Circuit data 2) (x : Bits data) :
    (resultTemplate (n := n) result).evalTemplate x =
      GarblingCircuit.constant (KESelectorCircuit.encodeOutput (KESelectorCircuit.parseOutput (result.eval x))) := by
  simp only [resultTemplate, Template.evalTemplate, Circuit.eval_mapOutput, Function.comp_apply,
    KESelectorCircuit.parseOutput]
  cases result.eval x 0 <;> cases result.eval x 1 <;> rfl

/-- The exact canonical output packaging, retaining all three output wires. -/
def packTemplate {data n o : Nat} (p : Template data n 1) (v : Template data n o) :
    Template data n (1+o) :=
  (p.fanout v).comp (.fixed
    ((Circuit.select (fun _ : Fin 1 => (0 : Fin 1).castAdd o)).fanout
      (Circuit.bundle (fun i : Fin o => Circuit.and.relabel
        (fun j => if j = 0 then (0 : Fin 1).castAdd o else i.natAdd 1)))))

@[simp] theorem packTemplate_exact {data n o : Nat} (p : Template data n 1)
    (v : Template data n o) (x : Bits data) :
    (packTemplate p v).evalTemplate x = pack (p.evalTemplate x) (v.evalTemplate x) := rfl

def programTemplate {data a r k fg cg : Nat} (d : Controls data a r k)
    (seed : Fin data) (f : Bounded (1+r) k fg) (c : OptionCircuit a cg) :
    Template data (a*(1+r)+2) 3 :=
  .choose d.branch
    (packTemplate (imageTemplate d f)
      ((Template.bundle (fun i => bitTemplate (d.mask i) i)).comp (.fixed c.val.val)))
    (packTemplate (guardTemplate d seed f) (resultTemplate d.result))

/-- Equality of literal circuit syntax, before padding or serialization. -/
theorem programTemplate_exact {data a r k fg cg : Nat} (d : Controls data a r k)
    (seed : Fin data) (f : Bounded (1+r) k fg) (c : OptionCircuit a cg) (x : Bits data) :
    (programTemplate d seed f c).evalTemplate x =
      programCircuit f (liftOptionProgram (d.program c x)) := by
  simp only [programTemplate, Template.evalTemplate, packTemplate_exact, imageTemplate_exact,
    guardTemplate_exact, resultTemplate_exact, Template.evalTemplate_bundle, bitTemplate_exact,
    Controls.program]
  cases d.branch.eval x 0 <;> rfl

end NuSeal.GCProgramSerialization
