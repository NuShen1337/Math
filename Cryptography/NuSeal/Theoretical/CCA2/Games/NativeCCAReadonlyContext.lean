import Theoretical.Transfer.Classical.ClassicalOracleBackendResources

set_option backward.isDefEq.respectTransparency false

/-! Retain a read-only private context around an actual native transition.
This adds only wiring, and gives the original transition no references to
the added context. Its reply remains separate from both kinds of state.
-/
namespace NuSeal.NativeCCA.ReadonlyContext
open NandArithmetic FiniteRealLaw ClassicalOracleBackend WrapperResources
abbrev Bits (n : Nat) := Fin n → Bool

abbrev inputWidth (a e s : Nat) := 1+(a+(e+s))

def labels {a e s : Nat} (coins : Nat) :
    Fin ((1+(a+s))+coins) → Fin (inputWidth a e s+coins) :=
  Fin.addCases
    (Fin.addCases (fun i : Fin 1 => (i.castAdd (a+(e+s))).castAdd coins)
      (Fin.addCases (fun i : Fin a => ((i.castAdd (e+s)).natAdd 1).castAdd coins)
        (fun i : Fin s => (((i.natAdd e).natAdd a).natAdd 1).castAdd coins)))
    (Fin.natAdd (inputWidth a e s))

def contextIndex (a e s coins : Nat) (i : Fin e) : Fin (inputWidth a e s+coins) :=
  (((i.castAdd s).natAdd a).natAdd 1).castAdd coins

def outputIndex (r e s : Nat) : Fin (r+(e+s)) → Fin (e+(r+s)) :=
  Fin.addCases (fun i => (i.castAdd s).natAdd e)
    (Fin.addCases (fun i => i.castAdd (r+s)) (fun i => (i.natAdd r).natAdd e))

def primitive {a r s s' : Nat} (base : Primitive (1+(a+s)) (r+s')) (e : Nat) :
    Primitive (inputWidth a e s) (r+(e+s')) :=
  ⟨base.coins,((Circuit.select (contextIndex a e s base.coins)).fanout
    (base.circuit.relabel (labels (e := e) base.coins))).mapOutput (outputIndex r e s')⟩

def input {a e s : Nat} (enabled : Bool) (args : Bits a) (context : Bits e) (state : Bits s) :
    Bits (inputWidth a e s) :=
  Fin.append (fun _ : Fin 1 => enabled) (Fin.append args (Fin.append context state))

def output {r e s : Nat} (context : Bits e) (result : Bits (r+s)) : Bits (r+(e+s)) :=
  Fin.append (fun i => result (i.castAdd s))
    (Fin.append context (fun i => result (i.natAdd r)))

theorem input_labels {a r e s : Nat} (base : Primitive (1+(a+s)) r)
    (enabled : Bool) (args : Bits a) (context : Bits e) (state : Bits s) (tape : Bits base.coins) :
    Fin.append (input enabled args context state) tape ∘ labels (e := e) base.coins =
      Fin.append (Fin.append (fun _ : Fin 1 => enabled) (Fin.append args state)) tape := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [labels,input]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [labels,input]
  · simp [labels]

theorem primitive_run {a r e s s' : Nat} (base : Primitive (1+(a+s)) (r+s'))
    (enabled : Bool) (args : Bits a) (context : Bits e) (state : Bits s) (tape : Bits base.coins) :
    (primitive base e).run (input enabled args context state) tape =
      output context (base.run (Fin.append (fun _ : Fin 1 => enabled) (Fin.append args state)) tape) := by
  simp only [primitive,Primitive.run,Circuit.eval_mapOutput,Circuit.eval_fanout,Circuit.eval_select,Circuit.eval_relabel]
  rw [input_labels]
  have hc : Fin.append (input enabled args context state) tape ∘ contextIndex a e s base.coins = context := by
    funext i
    simp [contextIndex,input]
  rw [hc]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [outputIndex,output]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [outputIndex,output]

theorem primitive_gates {a r e s s' : Nat} (base : Primitive (1+(a+s)) (r+s')) :
    (primitive base e).circuit.gates = base.circuit.gates := by simp [primitive]

theorem primitive_law {a r e s s' : Nat} (base : Primitive (1+(a+s)) (r+s'))
    (enabled : Bool) (args : Bits a) (context : Bits e) (state : Bits s) :
    (primitive base e).law (input enabled args context state) =
      (base.law (Fin.append (fun _ : Fin 1 => enabled) (Fin.append args state))).map (output context) := by
  apply eq_of_expect_eq
  intro test
  simp only [Primitive.law,expect_map]
  change (uniform (Bits base.coins)).expect (fun tape => test ((primitive base e).run
    (input enabled args context state) tape)) = _
  simp only [primitive_run]

theorem polynomial_family {a r s s' : Nat → Nat}
    (base : ∀ N, Primitive (1+(a N+s N)) (r N+s' N)) (e : Nat → Nat)
    (hbase : PolynomialFamily base) (he : PolynomiallyBounded e) :
    PolynomialFamily (fun N => primitive (base N) (e N)) := by
  have hres : PolynomiallyBounded (fun N => measuredResource (base N)) := hbase
  have ha : PolynomiallyBounded a := polynomiallyBounded_of_le hres (fun N => by dsimp [measuredResource]; omega)
  have hs : PolynomiallyBounded s := polynomiallyBounded_of_le hres (fun N => by dsimp [measuredResource]; omega)
  have hr : PolynomiallyBounded r := polynomiallyBounded_of_le hres (fun N => by dsimp [measuredResource]; omega)
  have hs' : PolynomiallyBounded s' := polynomiallyBounded_of_le hres (fun N => by dsimp [measuredResource]; omega)
  have hcoins : PolynomiallyBounded (fun N => (base N).coins) := polynomiallyBounded_of_le hres (fun N => by dsimp [measuredResource]; omega)
  have hg : PolynomiallyBounded (fun N => (base N).circuit.gates) := polynomiallyBounded_of_le hres (fun N => by dsimp [measuredResource]; omega)
  apply polynomialFamily_of_dimensions
  · exact polynomiallyBounded_add (polynomiallyBounded_const 1)
      (polynomiallyBounded_add ha (polynomiallyBounded_add he hs))
  · exact hcoins
  · exact polynomiallyBounded_add hr (polynomiallyBounded_add he hs')
  · simpa only [primitive_gates] using hg

end NuSeal.NativeCCA.ReadonlyContext
