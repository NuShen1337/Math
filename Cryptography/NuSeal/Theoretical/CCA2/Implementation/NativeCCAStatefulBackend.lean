import Theoretical.Transfer.Classical.ClassicalOracleBackendResources

set_option backward.isDefEq.respectTransparency false

/-! Compile the adversary's actual guarded oracle NAND syntax while carrying
a separate simulator state. Adversary wire references cannot read this state.
Each syntactic call gets one native transition and one disjoint fair tape.
Transitions take the enable bit explicitly and must implement disabled sites.
-/
namespace NuSeal.NativeCCA.StatefulBackend
open EncodedOracleDAG FiniteRealLaw NandArithmetic
open ClassicalOracleBackend

abbrev Implementation (sig : Signature) (stateWidth : Nat → Nat) :=
  (q : Nat) → (op : sig.Op) → Primitive (1+(sig.inputArity op+stateWidth q))
    (sig.outputArity op+stateWidth (q+1))

variable {sig : Signature} {stateWidth : Nat → Nat}

def coins (impl : Implementation sig stateWidth) {n w : Nat} (p : Program sig n w) : Nat :=
  match p with
  | .inputs _ => 0
  | .const prev _ | .nand prev _ _ => coins impl prev
  | .oracle prev op _ _ => coins impl prev + (impl prev.calls op).coins

def first {a b : Nat} (x : Bits (a+b)) : Bits a := fun i => x (i.castAdd b)
def second {a b : Nat} (x : Bits (a+b)) : Bits b := fun i => x (i.natAdd a)

def siteInput {w : Nat} (q : Nat) (op : sig.Op) (args : Fin (sig.inputArity op) → Fin w)
    (enable : Fin w) (a : Bits w) (state : Bits (stateWidth q)) :
    Bits (1+(sig.inputArity op+stateWidth q)) :=
  Fin.append (fun _ : Fin 1 => a enable) (Fin.append (a ∘ args) state)

def run (impl : Implementation sig stateWidth) {n w : Nat} (p : Program sig n w)
    (x : Bits n) (initial : Bits (stateWidth 0)) (tape : Bits (coins impl p)) :
    Bits w × Bits (stateWidth p.calls) :=
  match p with
  | .inputs _ => (x,initial)
  | .const prev bit =>
    let a := run impl prev x initial tape
    (appendBit a.1 bit,a.2)
  | .nand prev left right =>
    let a := run impl prev x initial tape
    (appendBit a.1 (!(a.1 left && a.1 right)),a.2)
  | .oracle prev op args enable =>
    let a := run impl prev x initial (fun i => tape (i.castAdd (impl prev.calls op).coins))
    let b := (impl prev.calls op).run (siteInput prev.calls op args enable a.1 a.2)
      (fun i => tape (i.natAdd (coins impl prev)))
    (Fin.append a.1 (first b),second b)

def appendWire {w s : Nat} : NandArithmetic.Circuit ((w+s)+1) ((w+1)+s) :=
  NandArithmetic.Circuit.select (Fin.addCases
    (Fin.lastCases (Fin.last (w+s)) (fun i => (i.castAdd s).castSucc))
    (fun i => (i.natAdd w).castSucc))

theorem eval_appendWire {w s : Nat} (a : Bits w) (state : Bits s) (bit : Bool) :
    appendWire.eval (Fin.append (Fin.append a state) (fun _ : Fin 1 => bit)) =
      Fin.append (appendBit a bit) state := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [append_singleton]
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [appendWire]
  · rw [append_singleton]
    simp only [appendWire,NandArithmetic.Circuit.eval_select,Function.comp_apply,Fin.addCases_right]
    rw [appendBit_old,Fin.append_right,Fin.append_right]

def site {w : Nat} (impl : Implementation sig stateWidth) (q : Nat) (op : sig.Op)
    (args : Fin (sig.inputArity op) → Fin w) (enable : Fin w) :
    Circuit ((w+stateWidth q)+(impl q op).coins) ((w+sig.outputArity op)+stateWidth (q+1)) :=
  let labels : Fin ((1+(sig.inputArity op+stateWidth q))+(impl q op).coins) →
      Fin ((w+stateWidth q)+(impl q op).coins) :=
    Fin.addCases
      (Fin.addCases (fun _ : Fin 1 => (enable.castAdd (stateWidth q)).castAdd (impl q op).coins)
        (Fin.addCases (fun i => ((args i).castAdd (stateWidth q)).castAdd (impl q op).coins)
          (fun i => (i.natAdd w).castAdd (impl q op).coins)))
      (Fin.natAdd (w+stateWidth q))
  ((NandArithmetic.Circuit.select (fun i : Fin w => (i.castAdd (stateWidth q)).castAdd (impl q op).coins)).fanout
    ((impl q op).circuit.relabel labels)).mapOutput
      (Fin.addCases
        (Fin.addCases (fun i => i.castAdd (sig.outputArity op+stateWidth (q+1)))
          (fun i => (i.castAdd (stateWidth (q+1))).natAdd w))
        (fun i => (i.natAdd (sig.outputArity op)).natAdd w))

theorem eval_site {w : Nat} (impl : Implementation sig stateWidth) (q : Nat) (op : sig.Op)
    (args : Fin (sig.inputArity op) → Fin w) (enable : Fin w)
    (a : Bits w) (state : Bits (stateWidth q)) (tape : Bits (impl q op).coins) :
    (site impl q op args enable).eval (Fin.append (Fin.append a state) tape) =
      Fin.append (Fin.append a (first ((impl q op).run (siteInput q op args enable a state) tape)))
        (second ((impl q op).run (siteInput q op args enable a state) tape)) := by
  have hin : Fin.append (Fin.append a state) tape ∘
      (Fin.addCases
        (Fin.addCases (fun _ : Fin 1 => (enable.castAdd (stateWidth q)).castAdd (impl q op).coins)
          (Fin.addCases (fun i => ((args i).castAdd (stateWidth q)).castAdd (impl q op).coins)
            (fun i => (i.natAdd w).castAdd (impl q op).coins)))
        (Fin.natAdd (w+stateWidth q))) = Fin.append (siteInput q op args enable a state) tape := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp [siteInput,Function.comp_def]
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [siteInput,Function.comp_def]
    · simp
  simp only [site,NandArithmetic.Circuit.eval_mapOutput,NandArithmetic.Circuit.eval_fanout,NandArithmetic.Circuit.eval_select,
    NandArithmetic.Circuit.eval_relabel,hin]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [Function.comp_def,Primitive.run,first]
  · simp [Function.comp_def,Primitive.run,second]

def lower (impl : Implementation sig stateWidth) {n w r : Nat} (p : Program sig n w)
    (input : Fin n → Fin r) (initial : Fin (stateWidth 0) → Fin r) (seed : Fin r)
    (tape : Fin (coins impl p) → Fin r) : NandArithmetic.Circuit r (w+stateWidth p.calls) :=
  match p with
  | .inputs _ => NandArithmetic.Circuit.select (Fin.append input initial)
  | .const prev bit =>
    ((lower impl prev input initial seed tape).fanout ((Gates.constant bit).relabel (fun _ => seed))).comp appendWire
  | .nand prev left right =>
    ((lower impl prev input initial seed tape).comp
      (Gates.appendNand (left.castAdd (stateWidth prev.calls)) (right.castAdd (stateWidth prev.calls)))).comp appendWire
  | .oracle prev op args enable =>
    ((lower impl prev input initial seed (fun i => tape (i.castAdd (impl prev.calls op).coins))).fanout
      (NandArithmetic.Circuit.select (fun i => tape (i.natAdd (coins impl prev))))).comp
        (site impl prev.calls op args enable)

theorem eval_lower (impl : Implementation sig stateWidth) {n w r : Nat} (p : Program sig n w)
    (input : Fin n → Fin r) (initial : Fin (stateWidth 0) → Fin r) (seed : Fin r)
    (tape : Fin (coins impl p) → Fin r) (x : Bits r) :
    (lower impl p input initial seed tape).eval x =
      Fin.append (run impl p (x ∘ input) (x ∘ initial) (x ∘ tape)).1
        (run impl p (x ∘ input) (x ∘ initial) (x ∘ tape)).2 := by
  induction p with
  | inputs =>
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [lower,run]
  | const prev bit ih =>
    simp only [lower,NandArithmetic.Circuit.eval_comp,NandArithmetic.Circuit.eval_fanout,NandArithmetic.Circuit.eval_relabel,ih]
    have hc : (Gates.constant bit).eval (x ∘ fun _ : Fin 1 => seed) = fun _ : Fin 1 => bit := by
      funext i
      exact Gates.eval_constant bit _ i
    rw [hc,eval_appendWire]
    rfl
  | nand prev left right ih =>
    simp only [lower,NandArithmetic.Circuit.eval_comp,ih,Gates.eval_appendNand,Fin.append_left]
    rw [← append_singleton,eval_appendWire]
    rfl
  | oracle prev op args enable ih =>
    simp only [lower,NandArithmetic.Circuit.eval_comp,NandArithmetic.Circuit.eval_fanout,NandArithmetic.Circuit.eval_select,ih,eval_site]
    rfl

def gateCount (impl : Implementation sig stateWidth) {n w : Nat} (p : Program sig n w) : Nat :=
  match p with
  | .inputs _ => 0
  | .const prev bit => gateCount impl prev + Gates.constantCost bit
  | .nand prev _ _ => gateCount impl prev + 1
  | .oracle prev op _ _ => gateCount impl prev + (impl prev.calls op).circuit.gates

theorem gates_site {w : Nat} (impl : Implementation sig stateWidth) (q : Nat) (op : sig.Op)
    (args : Fin (sig.inputArity op) → Fin w) (enable : Fin w) :
    (site impl q op args enable).gates = (impl q op).circuit.gates := by simp [site]

theorem gates_lower (impl : Implementation sig stateWidth) {n w r : Nat} (p : Program sig n w)
    (input : Fin n → Fin r) (initial : Fin (stateWidth 0) → Fin r) (seed : Fin r)
    (tape : Fin (coins impl p) → Fin r) :
    (lower impl p input initial seed tape).gates = gateCount impl p := by
  induction p with
  | inputs => rfl
  | const prev bit ih => simp [lower,gateCount,appendWire,ih]
  | nand prev left right ih => simp [lower,gateCount,appendWire,ih]
  | oracle prev op args enable ih => simp [lower,gateCount,gates_site,ih]

noncomputable def eval (impl : Implementation sig stateWidth) {n w : Nat} (p : Program sig n w)
    (x : Bits n) (initial : Bits (stateWidth 0)) : FiniteRealLaw (Bits w × Bits (stateWidth p.calls)) :=
  match p with
  | .inputs _ => FiniteRealLaw.pure (x,initial)
  | .const prev bit => (eval impl prev x initial).map (fun a => (appendBit a.1 bit,a.2))
  | .nand prev left right =>
    (eval impl prev x initial).map (fun a => (appendBit a.1 (!(a.1 left && a.1 right)),a.2))
  | .oracle prev op args enable => (eval impl prev x initial).bind (fun a =>
    ((impl prev.calls op).law (siteInput prev.calls op args enable a.1 a.2)).map
      (fun b => (Fin.append a.1 (first b),second b)))

/-- One full fair tape realizes the complete stateful law. No good-event
conditioning or omission of unused raw blocks occurs. -/
theorem run_law (impl : Implementation sig stateWidth) {n w : Nat} (p : Program sig n w)
    (x : Bits n) (initial : Bits (stateWidth 0)) :
    (uniform (Bits (coins impl p))).map (run impl p x initial) = eval impl p x initial := by
  induction p with
  | inputs =>
    apply eq_of_expect_eq
    intro test
    simp [run,eval,expect_map,expect_const]
  | const prev bit ih =>
    apply eq_of_expect_eq
    intro test
    have h := congrArg (fun μ => μ.expect (fun a => test (appendBit a.1 bit,a.2))) ih
    simpa only [run,eval,expect_map,coins] using h
  | nand prev left right ih =>
    apply eq_of_expect_eq
    intro test
    have h := congrArg (fun μ => μ.expect (fun a => test (appendBit a.1 (!(a.1 left && a.1 right)),a.2))) ih
    simpa only [run,eval,expect_map,coins] using h
  | oracle prev op args enable ih =>
    apply eq_of_expect_eq
    intro test
    rw [expect_map]
    change (uniform (Bits (coins impl prev + (impl prev.calls op).coins))).expect _ = _
    rw [expect_uniform_append]
    simp only [run,Fin.append_left,Fin.append_right]
    have h := congrArg (fun μ => μ.expect (fun a =>
      (uniform (Bits (impl prev.calls op).coins)).expect (fun t =>
        let b := (impl prev.calls op).run (siteInput prev.calls op args enable a.1 a.2) t
        test (Fin.append a.1 (first b),second b)))) ih
    simpa only [eval,expect_map,expect_bind,Primitive.law] using h

/-- The compiled attacker exposes only the source output wires. Simulator
state is retained internally through the computation and discarded here. -/
def compile {n m : Nat} (impl : Implementation sig stateWidth) (c : EncodedOracleDAG.Circuit sig n m) :
    NandArithmetic.Circuit ((n+stateWidth 0)+(1+coins impl c.program)) m :=
  (lower impl c.program
    (fun i => (i.castAdd (stateWidth 0)).castAdd (1+coins impl c.program))
    (fun i => (i.natAdd n).castAdd (1+coins impl c.program))
    ((0 : Fin (1+coins impl c.program)).natAdd (n+stateWidth 0))
    (fun i => (i.natAdd 1).natAdd (n+stateWidth 0))).mapOutput
      (fun i => (c.output i).castAdd (stateWidth c.program.calls))

theorem eval_compile {n m : Nat} (impl : Implementation sig stateWidth) (c : EncodedOracleDAG.Circuit sig n m)
    (x : Bits n) (initial : Bits (stateWidth 0)) (seed : Bool) (tape : Bits (coins impl c.program)) :
    (compile impl c).eval (rawInput (Fin.append x initial) seed tape) =
      (run impl c.program x initial tape).1 ∘ c.output := by
  rw [compile,NandArithmetic.Circuit.eval_mapOutput,eval_lower]
  simp [rawInput,Function.comp_def]

theorem gates_compile {n m : Nat} (impl : Implementation sig stateWidth) (c : EncodedOracleDAG.Circuit sig n m) :
    (compile impl c).gates = gateCount impl c.program := by
  simp only [compile,NandArithmetic.Circuit.gates_mapOutput,gates_lower]

def compiledPrimitive {n m : Nat} (impl : Implementation sig stateWidth)
    (c : EncodedOracleDAG.Circuit sig n m) : Primitive (n+stateWidth 0) m :=
  ⟨1+coins impl c.program,compile impl c⟩

theorem compiled_law {n m : Nat} (impl : Implementation sig stateWidth)
    (c : EncodedOracleDAG.Circuit sig n m) (x : Bits n) (initial : Bits (stateWidth 0)) :
    (compiledPrimitive impl c).law (Fin.append x initial) =
      (eval impl c.program x initial).map (fun a => a.1 ∘ c.output) := by
  apply eq_of_expect_eq
  intro test
  simp only [Primitive.law,Primitive.run,compiledPrimitive,expect_map]
  rw [expect_uniform_append]
  have hseed (seed : Bits 1) :
      (uniform (Bits (coins impl c.program))).expect
        (fun tape => test ((compile impl c).eval (Fin.append (Fin.append x initial) (Fin.append seed tape)))) =
        (eval impl c.program x initial).expect (fun a => test (a.1 ∘ c.output)) := by
    have hs : seed = fun _ : Fin 1 => seed 0 := by funext i; congr 1; exact Fin.eq_zero i
    rw [hs]
    change (uniform (Bits (coins impl c.program))).expect
      (fun tape => test ((compile impl c).eval (rawInput (Fin.append x initial) (seed 0) tape))) = _
    simp only [eval_compile]
    have h := congrArg (fun μ => μ.expect (fun a => test (a.1 ∘ c.output))) (run_law impl c.program x initial)
    simpa only [expect_map] using h
  simp only [hseed,expect_const]

theorem coins_le (impl : Implementation sig stateWidth) {n w : Nat} (p : Program sig n w) (bound : Nat)
    (hbound : ∀ q, q ≤ p.calls → ∀ op, (impl q op).coins ≤ bound) :
    coins impl p ≤ p.calls * bound := by
  induction p with
  | inputs => simp [coins,Program.calls]
  | const prev bit ih => exact ih hbound
  | nand prev left right ih => exact ih hbound
  | oracle prev op args enable ih =>
    have hp : prev.calls ≤ (Program.oracle prev op args enable).calls := by simp [Program.calls]
    have hprev := ih (fun q hq op => hbound q (hq.trans hp) op)
    have hstep := hbound prev.calls hp op
    simp only [coins,Program.calls]
    calc
      _ ≤ prev.calls*bound+bound := add_le_add hprev hstep
      _ = (prev.calls+1)*bound := by ring

theorem gateCount_le (impl : Implementation sig stateWidth) {n w : Nat} (p : Program sig n w) (bound : Nat)
    (hbound : ∀ q, q ≤ p.calls → ∀ op, (impl q op).circuit.gates ≤ bound) :
    gateCount impl p ≤ 3*p.constants+p.gates+p.calls*bound := by
  induction p with
  | inputs => simp [gateCount,Program.calls,Program.constants,Program.gates]
  | const prev bit ih =>
    have hprev := ih hbound
    have hb : Gates.constantCost bit ≤ 3 := by cases bit <;> decide
    simp only [gateCount,Program.constants,Program.gates,Program.calls]
    omega
  | nand prev left right ih =>
    have hprev := ih hbound
    simp only [gateCount,Program.constants,Program.gates,Program.calls]
    omega
  | oracle prev op args enable ih =>
    have hp : prev.calls ≤ (Program.oracle prev op args enable).calls := by simp [Program.calls]
    have hprev := ih (fun q hq op => hbound q (hq.trans hp) op)
    have hstep := hbound prev.calls hp op
    simp only [gateCount,Program.constants,Program.gates,Program.calls]
    calc
      _ ≤ (3*prev.constants+prev.gates+prev.calls*bound)+bound := add_le_add hprev hstep
      _ = 3*prev.constants+prev.gates+(prev.calls+1)*bound := by ring

/-- All circuit code, fair bits, working wires, control/advice and the
physical TM2 clock are bounded by one polynomial before fixing the index. -/
theorem polynomial_compiled_family {signatures : Nat → Signature} {states : Nat → Nat → Nat}
    {inputs outputs : Nat → Nat} (impl : ∀ N, Implementation (signatures N) (states N))
    (c : ∀ N, EncodedOracleDAG.Circuit (signatures N) (inputs N) (outputs N))
    (coinBound gateBound : Nat → Nat)
    (hi : WrapperResources.PolynomiallyBounded inputs)
    (hs : WrapperResources.PolynomiallyBounded (fun N => states N 0))
    (ho : WrapperResources.PolynomiallyBounded outputs)
    (hc : WrapperResources.PolynomiallyBounded (fun N => (c N).program.constants))
    (hg : WrapperResources.PolynomiallyBounded (fun N => (c N).program.gates))
    (hq : WrapperResources.PolynomiallyBounded (fun N => (c N).program.calls))
    (hr : WrapperResources.PolynomiallyBounded coinBound)
    (hb : WrapperResources.PolynomiallyBounded gateBound)
    (hcoins : ∀ N q, q ≤ (c N).program.calls → ∀ op, (impl N q op).coins ≤ coinBound N)
    (hgates : ∀ N q, q ≤ (c N).program.calls → ∀ op, (impl N q op).circuit.gates ≤ gateBound N) :
    PolynomialFamily (fun N => compiledPrimitive (impl N) (c N)) := by
  open WrapperResources in
  have hraw := polynomiallyBounded_add (polynomiallyBounded_const 1)
    (polynomiallyBounded_of_le (polynomiallyBounded_mul hq hr)
      (fun N => coins_le (impl N) (c N).program (coinBound N) (hcoins N)))
  open WrapperResources in
  have hgate := polynomiallyBounded_of_le
    (polynomiallyBounded_add
      (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 3) hc) hg)
      (polynomiallyBounded_mul hq hb))
    (fun N => gateCount_le (impl N) (c N).program (gateBound N) (hgates N))
  apply polynomialFamily_of_dimensions
  · exact WrapperResources.polynomiallyBounded_add hi hs
  · exact hraw
  · exact ho
  · simpa only [compiledPrimitive,gates_compile] using hgate

end NuSeal.NativeCCA.StatefulBackend

