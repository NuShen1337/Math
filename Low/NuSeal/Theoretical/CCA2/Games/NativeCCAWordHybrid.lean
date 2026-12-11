import Theoretical.CCA2.Implementation.NativeCCAControllerResources

set_option backward.isDefEq.respectTransparency false

/-! Actual native word ciphertext with one externally supplied bit cipher.
Every other coordinate uses the original bit encryptor and full fair tape.
The selected coordinate's reserved tape is retained but not used in output.
-/
namespace NuSeal.NativeCCA.WordHybrid
open EncodedOracleDAG ClassicalOracleBackend FiniteRealLaw

abbrev inputWidth (p c ell : Nat) := p+(ell+(ell+c))

def input {p c ell : Nat} (pub : Bits p) (s0 s1 : Bits ell) (challenge : Bits c) : Bits (inputWidth p c ell) :=
  Fin.append pub (Fin.append s0 (Fin.append s1 challenge))

def payload {ell : Nat} (j : Fin ell) (s0 s1 : Bits ell) : Bits ell := fun i => if i < j then s1 i else s0 i
def fake {p c ell : Nat} (base : Primitive (p+1) c) (pub : Bits p) (j : Fin ell) (s0 s1 : Bits ell)
    (challenge : Bits c) (tapes : Fin ell → Bits base.coins) : Fin ell → Bits c :=
  fun i => if i = j then challenge else base.run (Fin.append pub (fun _ : Fin 1 => payload j s0 s1 i)) (tapes i)

def labels {p c ell : Nat} (base : Primitive (p+1) c) (j : Fin ell) :
    Fin ((p+ell)+ell*base.coins) → Fin (inputWidth p c ell+ell*base.coins) :=
  Fin.addCases (Fin.addCases
    (fun i => (i.castAdd (ell+(ell+c))).castAdd (ell*base.coins))
    (fun i => if i < j then (((i.castAdd c).natAdd ell).natAdd p).castAdd (ell*base.coins)
      else ((i.castAdd (ell+c)).natAdd p).castAdd (ell*base.coins)))
    (Fin.natAdd (inputWidth p c ell))

def challengeIndex {p c ell : Nat} (base : Primitive (p+1) c) (i : Fin c) : Fin (inputWidth p c ell+ell*base.coins) :=
  (((i.natAdd ell).natAdd ell).natAdd p).castAdd (ell*base.coins)

def outputIndex {c ell : Nat} (j : Fin ell) (i : Fin (ell*c)) : Fin ((ell*c)+c) :=
  let pair := finProdFinEquiv.symm i
  if pair.1 = j then pair.2.natAdd (ell*c) else i.castAdd c

def circuit {p c ell : Nat} (base : Primitive (p+1) c) (j : Fin ell) :
    NandArithmetic.Circuit (inputWidth p c ell+ell*base.coins) (ell*c) :=
  (((WordEncryption.circuit base ell).relabel (labels base j)).fanout
    (NandArithmetic.Circuit.select (challengeIndex base))).mapOutput (outputIndex j)

def primitive {p c ell : Nat} (base : Primitive (p+1) c) (j : Fin ell) : Primitive (inputWidth p c ell) (ell*c) :=
  ⟨ell*base.coins,circuit base j⟩

theorem primitive_run {p c ell : Nat} (base : Primitive (p+1) c) (pub : Bits p) (j : Fin ell) (s0 s1 : Bits ell)
    (challenge : Bits c) (tapes : Fin ell → Bits base.coins) :
    (primitive base j).run (input pub s0 s1 challenge) (Circuit.flattenBundle tapes) =
      Circuit.flattenBundle (fake base pub j s0 s1 challenge tapes) := by
  have hl : Fin.append (input pub s0 s1 challenge) (Circuit.flattenBundle tapes) ∘ labels base j =
      Fin.append (Fin.append pub (payload j s0 s1)) (Circuit.flattenBundle tapes) := by
    funext i
    refine Fin.addCases (fun d => ?_) (fun d => ?_) i
    · refine Fin.addCases (fun e => ?_) (fun e => ?_) d
      · simp [labels,input]
      · by_cases h : e < j <;> simp [labels,input,payload,h]
    · simp [labels]
  have hc : Fin.append (input pub s0 s1 challenge) (Circuit.flattenBundle tapes) ∘ challengeIndex base = challenge := by
    funext i
    simp [input,challengeIndex]
  change (circuit base j).eval (Fin.append (input pub s0 s1 challenge) (Circuit.flattenBundle tapes)) = _
  rw [circuit,NandArithmetic.Circuit.eval_mapOutput,NandArithmetic.Circuit.eval_fanout,NandArithmetic.Circuit.eval_relabel,hl,
    NandArithmetic.Circuit.eval_select,hc]
  change (Fin.append ((WordEncryption.primitive base ell).run (Fin.append pub (payload j s0 s1)) (Circuit.flattenBundle tapes)) challenge) ∘
    outputIndex j = _
  rw [WordEncryption.primitive_run]
  funext i
  obtain ⟨⟨r,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  by_cases h : r = j <;> simp [outputIndex,fake,h]

theorem gates {p c ell : Nat} (base : Primitive (p+1) c) (j : Fin ell) : (primitive base j).circuit.gates = ell*base.circuit.gates := by
  simp [primitive,circuit,WordEncryption.circuit,WordEncryption.bundle_gates]

theorem primitive_law {p c ell : Nat} (base : Primitive (p+1) c) (pub : Bits p) (j : Fin ell) (s0 s1 : Bits ell) (challenge : Bits c) :
    (primitive base j).law (input pub s0 s1 challenge) =
      (uniform (Fin ell → Bits base.coins)).map (fun tapes => Circuit.flattenBundle (fake base pub j s0 s1 challenge tapes)) := by
  apply eq_of_expect_eq
  intro test
  simp only [Primitive.law,expect_map]
  change (uniform (Bits (ell*base.coins))).expect _ = _
  rw [← uniform_map_equivalence (WordEncryption.flatEquiv ell base.coins)]
  simp only [expect_map]
  change (uniform (Fin ell → Bits base.coins)).expect
    (fun tapes => test ((primitive base j).run (input pub s0 s1 challenge) (Circuit.flattenBundle tapes))) = _
  simp only [primitive_run]

/-- The same physical resource envelope works for every fixed-coordinate
advice function. Nothing in the dimensions or gate count depends on j.
-/
theorem polynomial_family {p c ell : Nat → Nat} (base : ∀ N, Primitive (p N+1) (c N))
    (hbase : PolynomialFamily base) (hell : WrapperResources.PolynomiallyBounded ell)
    (coordinate : ∀ N, Fin (ell N)) : PolynomialFamily (fun N => primitive (base N) (coordinate N)) := by
  open WrapperResources in
  have hp : PolynomiallyBounded p := polynomiallyBounded_of_le hbase (fun N => by dsimp [measuredResource]; omega)
  open WrapperResources in
  have hc : PolynomiallyBounded c := polynomiallyBounded_of_le hbase (fun N => by dsimp [measuredResource]; omega)
  open WrapperResources in
  have hr : PolynomiallyBounded (fun N => (base N).coins) := polynomiallyBounded_of_le hbase (fun N => by dsimp [measuredResource]; omega)
  open WrapperResources in
  have hg : PolynomiallyBounded (fun N => (base N).circuit.gates) := polynomiallyBounded_of_le hbase (fun N => by dsimp [measuredResource]; omega)
  apply polynomialFamily_of_dimensions
  · exact WrapperResources.polynomiallyBounded_add hp
      (WrapperResources.polynomiallyBounded_add hell (WrapperResources.polynomiallyBounded_add hell hc))
  · exact WrapperResources.polynomiallyBounded_mul hell hr
  · exact WrapperResources.polynomiallyBounded_mul hell hc
  · simpa only [gates] using WrapperResources.polynomiallyBounded_mul hell hg

end NuSeal.NativeCCA.WordHybrid
