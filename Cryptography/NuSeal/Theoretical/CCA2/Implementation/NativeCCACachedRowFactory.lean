import Theoretical.CCA2.Games.NativeCCAOracleBundle
import Theoretical.CCA2.Implementation.NativeCCATableRefinement

set_option backward.isDefEq.respectTransparency false

/-! Generate a trusted full oracle row and its cached public re-encryption.
Only G/J/H/T bits are sampled uniformly. The cached core is computed from G
by the actual native word circuit; it is never an independent random field.
-/
namespace NuSeal.NativeCCA.CachedRowFactory
open NandArithmetic FiniteRealLaw WrapperResources WordEncryption
open ClassicalOracleBackend

abbrev bundleWidth {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) := OracleBundle.width (ell*base.coins) t
abbrev valueWidth {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) := bundleWidth base ell t+ell*c

def coreLabels {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) :
    Fin ((p+ell)+ell*base.coins) → Fin ((p+ell)+bundleWidth base ell t) :=
  Fin.addCases (Fin.castAdd (bundleWidth base ell t))
    (fun i => (OracleBundle.coinsIndex (ell*base.coins) t i).natAdd (p+ell))

def primitive {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) :
    Primitive (p+ell) (valueWidth base ell t) :=
  ⟨bundleWidth base ell t,
    (Circuit.select (Fin.natAdd (p+ell))).fanout
      ((WordEncryption.circuit base ell).relabel (coreLabels base ell t))⟩

def core {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p) (seed : Bits ell)
    (packet : Bits (bundleWidth base ell t)) : Bits (ell*c) :=
  (WordEncryption.primitive base ell).run (Fin.append pub seed)
    (packet ∘ OracleBundle.coinsIndex (ell*base.coins) t)

def value {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p) (seed : Bits ell)
    (packet : Bits (bundleWidth base ell t)) : Bits (valueWidth base ell t) :=
  Fin.append packet (core base pub seed packet)

theorem core_input {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p) (seed : Bits ell)
    (packet : Bits (bundleWidth base ell t)) :
    Fin.append (Fin.append pub seed) packet ∘ coreLabels base ell t =
      Fin.append (Fin.append pub seed) (packet ∘ OracleBundle.coinsIndex (ell*base.coins) t) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [coreLabels]

theorem primitive_run {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p) (seed : Bits ell)
    (packet : Bits (bundleWidth base ell t)) :
    (primitive base ell t).run (Fin.append pub seed) packet = value base pub seed packet := by
  simp only [primitive,Primitive.run,Circuit.eval_fanout,Circuit.eval_select,Circuit.eval_relabel,core_input]
  have hp : Fin.append (Fin.append pub seed) packet ∘ Fin.natAdd (p+ell) = packet := by funext i; simp
  rw [hp]
  rfl

theorem primitive_gates {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) :
    (primitive base ell t).circuit.gates = ell*base.circuit.gates := by
  simp [primitive,WordEncryption.circuit,WordEncryption.bundle_gates]

theorem primitive_law {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p) (seed : Bits ell) :
    (primitive base ell t).law (Fin.append pub seed) =
      (uniform (Bits (bundleWidth base ell t))).map (value base pub seed) := by
  apply eq_of_expect_eq
  intro test
  simp only [Primitive.law,expect_map]
  change (uniform (Bits (bundleWidth base ell t))).expect
    (fun packet => test ((primitive base ell t).run (Fin.append pub seed) packet)) = _
  simp only [primitive_run]

def decodeBundle {p c ell t : Nat} (base : Primitive (p+1) c) (x : Bits (valueWidth base ell t)) :
    OracleBundle.Bundle (ell*base.coins) t := OracleBundle.decode (x ∘ Fin.castAdd (ell*c))

def decodeCore {p c ell t : Nat} (base : Primitive (p+1) c) (x : Bits (valueWidth base ell t)) : Bits (ell*c) :=
  x ∘ Fin.natAdd (bundleWidth base ell t)

theorem value_bundle {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p) (seed : Bits ell)
    (packet : Bits (bundleWidth base ell t)) :
    decodeBundle base (value base pub seed packet) = OracleBundle.decode packet := by
  have h : value base pub seed packet ∘ Fin.castAdd (ell*c) = packet := by funext i; simp [value]
  rw [decodeBundle,h]

/-- The four oracle fields have exactly the existing uniform bundle law.
The additional cached core is computed from G and does not alter this marginal. -/
theorem bundle_law {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p) (seed : Bits ell) :
    ((primitive base ell t).law (Fin.append pub seed)).map (decodeBundle base) =
      uniform (OracleBundle.Bundle (ell*base.coins) t) := by
  rw [primitive_law]
  apply eq_of_expect_eq
  intro test
  simp only [expect_map,value_bundle]
  have h := congrArg (fun law => law.expect test) (OracleBundle.uniform_decode (ell*base.coins) t)
  simpa only [expect_map] using h

theorem value_core {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p) (seed : Bits ell)
    (packet : Bits (bundleWidth base ell t)) :
    decodeCore base (value base pub seed packet) = core base pub seed packet := by
  funext i
  simp [decodeCore,value]

def Valid {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p) (seed : Bits ell)
    (x : Bits (valueWidth base ell t)) : Prop :=
  decodeCore base x = (WordEncryption.primitive base ell).run (Fin.append pub seed) (decodeBundle base x).1

theorem value_valid {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p) (seed : Bits ell)
    (packet : Bits (bundleWidth base ell t)) : Valid base pub seed (value base pub seed packet) := by
  rw [Valid,value_core,value_bundle]
  rfl

def tableRow {p c ell t : Nat} (base : Primitive (p+1) c) (occupied : Bool)
    (x : Bits (valueWidth base ell t)) : TableLogic.Row (ell*c) t :=
  let b := decodeBundle base x
  ⟨occupied,decodeCore base x,b.2.1,b.2.2.1,b.2.2.2⟩

theorem tableRow_source {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p)
    (full : Bits ell → Bits (valueWidth base ell t)) (hfull : ∀ seed, Valid base pub seed (full seed)) (seed : Bits ell) :
    tableRow base true (full seed) = TableLogic.sourceRow
      (fun s tapes => (WordEncryption.primitive base ell).run (Fin.append pub s) tapes)
      (InteractionLazy.oracles (fun s => decodeBundle base (full s))) seed := by
  unfold tableRow TableLogic.sourceRow InteractionLazy.oracles
  rw [show decodeCore base (full seed) = _ from hfull seed]

theorem polynomial_factory_family {p c : Nat → Nat} (base : ∀ N, Primitive (p N+1) (c N))
    (ell t : Nat → Nat) (hbase : PolynomialFamily base)
    (hell : PolynomiallyBounded ell) (ht : PolynomiallyBounded t) :
    PolynomialFamily (fun N => primitive (base N) (ell N) (t N)) := by
  have hres : PolynomiallyBounded (fun N => measuredResource (base N)) := hbase
  have hp : PolynomiallyBounded p := polynomiallyBounded_of_le hres (fun N => by dsimp [measuredResource]; omega)
  have hc : PolynomiallyBounded c := polynomiallyBounded_of_le hres (fun N => by dsimp [measuredResource]; omega)
  have hr : PolynomiallyBounded (fun N => (base N).coins) := polynomiallyBounded_of_le hres (fun N => by dsimp [measuredResource]; omega)
  have hg : PolynomiallyBounded (fun N => (base N).circuit.gates) := polynomiallyBounded_of_le hres (fun N => by dsimp [measuredResource]; omega)
  have hbundle := polynomiallyBounded_add (polynomiallyBounded_mul hell hr)
    (polynomiallyBounded_add ht (polynomiallyBounded_add (polynomiallyBounded_const 1) (polynomiallyBounded_add ht ht)))
  apply polynomialFamily_of_dimensions
  · exact polynomiallyBounded_add hp hell
  · exact hbundle
  · exact polynomiallyBounded_add hbundle (polynomiallyBounded_mul hell hc)
  · simpa only [primitive_gates] using polynomiallyBounded_mul hell hg

end NuSeal.NativeCCA.CachedRowFactory
