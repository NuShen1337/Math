import Theoretical.Transfer.Classical.ClassicalOracleBackendResources
import Theoretical.Circuits.EncodedOracleDAGBundle

set_option backward.isDefEq.respectTransparency false

/-! Actual word re-encryption using every raw bit of the native bit program.
Each bit circuit is inlined once with the shared public input and its own
complete tape. No encryptor callback or ideal inner sampler is introduced.
-/
namespace NuSeal.NativeCCA.WordEncryption
open NandArithmetic FiniteRealLaw WrapperResources
open ClassicalOracleBackend
open scoped BigOperators

abbrev Bits (n : Nat) := Fin n → Bool

def flatEquiv (q width : Nat) : (Fin q → Bits width) ≃ Bits (q*width) where
  toFun := EncodedOracleDAG.Circuit.flattenBundle
  invFun x := fun i j => x (finProdFinEquiv (i,j))
  left_inv x := by funext i j; simp
  right_inv x := by
    funext i
    obtain ⟨⟨r,b⟩,rfl⟩ := finProdFinEquiv.surjective i
    simp

def bundle {n width : Nat} : {q : Nat} → (Fin q → Circuit n width) → Circuit n (q*width)
  | 0,_ => Circuit.select (fun i => Fin.elim0 (Fin.cast (Nat.zero_mul width) i))
  | q+1,cs => ((cs 0).fanout (bundle (fun i : Fin q => cs i.succ))).mapOutput
      EncodedOracleDAG.Circuit.bundleJoinIndex

theorem bundle_eval {n width q : Nat} (cs : Fin q → Circuit n width) (x : Bits n) :
    (bundle cs).eval x = EncodedOracleDAG.Circuit.flattenBundle (fun i => (cs i).eval x) := by
  induction q with
  | zero => funext i; exact Fin.elim0 (Fin.cast (Nat.zero_mul width) i)
  | succ q ih =>
    rw [bundle,Circuit.eval_mapOutput,Circuit.eval_fanout,ih,
      EncodedOracleDAG.Circuit.append_flattenBundle]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem bundle_gates {n width q : Nat} (cs : Fin q → Circuit n width) :
    (bundle cs).gates = ∑ i, (cs i).gates := by
  induction q with
  | zero => simp [bundle]
  | succ q ih => simp [bundle,ih,Fin.sum_univ_succ]

def labels {p c ell : Nat} (base : Primitive (p+1) c) (i : Fin ell) :
    Fin ((p+1)+base.coins) → Fin ((p+ell)+ell*base.coins) :=
  Fin.addCases
    (Fin.addCases (fun j : Fin p => (j.castAdd ell).castAdd (ell*base.coins))
      (fun _ : Fin 1 => (i.natAdd p).castAdd (ell*base.coins)))
    (fun j => (finProdFinEquiv (i,j)).natAdd (p+ell))

def circuit {p c : Nat} (base : Primitive (p+1) c) (ell : Nat) :
    Circuit ((p+ell)+ell*base.coins) (ell*c) := bundle (fun i => base.circuit.relabel (labels base i))

def primitive {p c : Nat} (base : Primitive (p+1) c) (ell : Nat) : Primitive (p+ell) (ell*c) :=
  ⟨ell*base.coins,circuit base ell⟩

theorem labels_input {p c ell : Nat} (base : Primitive (p+1) c) (i : Fin ell)
    (pub : Bits p) (word : Bits ell) (tapes : Fin ell → Bits base.coins) :
    Fin.append (Fin.append pub word) (EncodedOracleDAG.Circuit.flattenBundle tapes) ∘ labels base i =
      Fin.append (Fin.append pub (fun _ : Fin 1 => word i)) (tapes i) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [labels]
  · simp [labels]

theorem primitive_run {p c ell : Nat} (base : Primitive (p+1) c)
    (pub : Bits p) (word : Bits ell) (tapes : Fin ell → Bits base.coins) :
    (primitive base ell).run (Fin.append pub word) (EncodedOracleDAG.Circuit.flattenBundle tapes) =
      EncodedOracleDAG.Circuit.flattenBundle (fun i => base.run (Fin.append pub (fun _ : Fin 1 => word i)) (tapes i)) := by
  simp only [primitive,Primitive.run,circuit,bundle_eval,Circuit.eval_relabel,labels_input]

theorem primitive_gates {p c : Nat} (base : Primitive (p+1) c) (ell : Nat) :
    (primitive base ell).circuit.gates = ell*base.circuit.gates := by
  simp [primitive,circuit,bundle_gates]

/-- Exact full native word law. All original bit-sampler failure outcomes
and unused subroutine tape bits remain in the experiment. -/
theorem primitive_law {p c ell : Nat} (base : Primitive (p+1) c) (pub : Bits p) (word : Bits ell) :
    (primitive base ell).law (Fin.append pub word) =
      (independent (fun i => base.law (Fin.append pub (fun _ : Fin 1 => word i)))).map
        EncodedOracleDAG.Circuit.flattenBundle := by
  apply eq_of_expect_eq
  intro test
  simp only [Primitive.law,primitive,expect_map]
  rw [← uniform_map_equivalence (flatEquiv ell base.coins)]
  simp only [expect_map,flatEquiv]
  change (uniform (Fin ell → Bits base.coins)).expect
    (fun tapes => test ((primitive base ell).run (Fin.append pub word)
      (EncodedOracleDAG.Circuit.flattenBundle tapes))) = _
  simp only [primitive_run]
  rw [uniform_pi]
  have h := congrArg (fun μ => μ.expect (fun outputs => test (EncodedOracleDAG.Circuit.flattenBundle outputs)))
    (independent_map (fun _ : Fin ell => uniform (Bits base.coins))
      (fun i => base.run (Fin.append pub (fun _ : Fin 1 => word i))))
  simpa only [expect_map,Primitive.law] using h

theorem polynomial_word_family {p c : Nat → Nat} (base : ∀ N, Primitive (p N+1) (c N))
    (ell : Nat → Nat) (hbase : PolynomialFamily base) (hell : PolynomiallyBounded ell) :
    PolynomialFamily (fun N => primitive (base N) (ell N)) := by
  have hres : PolynomiallyBounded (fun N => measuredResource (base N)) := hbase
  have hp : PolynomiallyBounded p := polynomiallyBounded_of_le hres (fun N => by
    dsimp [measuredResource]
    omega)
  have hc : PolynomiallyBounded c := polynomiallyBounded_of_le hres (fun N => by
    dsimp [measuredResource]
    omega)
  have hcoins : PolynomiallyBounded (fun N => (base N).coins) := polynomiallyBounded_of_le hres (fun N => by
    dsimp [measuredResource]
    omega)
  have hg : PolynomiallyBounded (fun N => (base N).circuit.gates) := polynomiallyBounded_of_le hres (fun N => by
    dsimp [measuredResource]
    omega)
  apply polynomialFamily_of_dimensions
  · exact polynomiallyBounded_add hp hell
  · exact polynomiallyBounded_mul hell hcoins
  · exact polynomiallyBounded_mul hell hc
  · simpa only [primitive_gates] using polynomiallyBounded_mul hell hg

end NuSeal.NativeCCA.WordEncryption
