import Theoretical.CCA2.Games.NativeCCAResponseDistribution

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! The complete ciphertext-only response is an admitted actual NAND family.
The final quantifier order provides one measured physical resource envelope
for all coordinates, including nonuniform coordinate advice.
-/
namespace NuSeal.NativeCCA.ResponseResources
open EncodedOracleDAG ClassicalOracleBackend SamplingTwoStage WrapperResources

variable {p c ell t a s : Nat → Nat}
  (base : ∀ N, Primitive (p N+1) (c N))
  (source0 : ∀ N, First (base N) (ell N) (t N) (p N+a N) (s N))
  (source1 : ∀ N, Second (base N) (ell N) (t N) (p N+a N) (s N))
  (hbase : PolynomialFamily base) (hell : PolynomiallyBounded ell) (ht : PolynomiallyBounded t)
  (ha : PolynomiallyBounded a)
  (hc0 : PolynomiallyBounded (fun N => (source0 N).program.constants))
  (hg0 : PolynomiallyBounded (fun N => (source0 N).program.gates))
  (hq0 : PolynomiallyBounded (fun N => (source0 N).program.calls))
  (hc1 : PolynomiallyBounded (fun N => (source1 N).program.constants))
  (hg1 : PolynomiallyBounded (fun N => (source1 N).program.gates))
  (hq1 : PolynomiallyBounded (fun N => (source1 N).program.calls))

include hbase hell ht ha hc0 hg0 hq0 hc1 hg1 hq1 in
theorem polynomial_family (coordinate : ∀ N, Fin (ell N)) :
    PolynomialFamily (fun N => ResponseCircuit.primitive (base N) (source0 N) (source1 N) (coordinate N)) := by
  have hp : PolynomiallyBounded p := polynomiallyBounded_of_le hbase (fun N => by dsimp [measuredResource]; omega)
  have hc : PolynomiallyBounded c := polynomiallyBounded_of_le hbase (fun N => by dsimp [measuredResource]; omega)
  have hr : PolynomiallyBounded (fun N => (base N).coins) := polynomiallyBounded_of_le hbase (fun N => by dsimp [measuredResource]; omega)
  have hg : PolynomiallyBounded (fun N => (base N).circuit.gates) := polynomiallyBounded_of_le hbase (fun N => by dsimp [measuredResource]; omega)
  have hcontroller := ControllerResources.polynomial_controller base source0 source1 hbase hell ht
    (polynomiallyBounded_add hp ha) hc0 hg0 hq0 hc1 hg1 hq1
  have hcontrolCoins : PolynomiallyBounded (fun N => ResponseWiring.controllerCoins (base N) (source0 N) (source1 N)) :=
    polynomiallyBounded_of_le hcontroller (fun N => by dsimp [measuredResource,QueryController.primitive,ResponseWiring.controllerCoins]; omega)
  have hcontrolGates : PolynomiallyBounded (fun N => (QueryController.primitive (base N) (source0 N) (source1 N)).circuit.gates) :=
    polynomiallyBounded_of_le hcontroller (fun N => by dsimp [measuredResource]; omega)
  apply polynomialFamily_of_dimensions
  · exact polynomiallyBounded_add hp hc
  · change PolynomiallyBounded (fun N => ResponseWiring.coins (base N) (source0 N) (source1 N))
    exact polynomiallyBounded_add hell (polynomiallyBounded_add hell (polynomiallyBounded_add ha
      (polynomiallyBounded_add (polynomiallyBounded_add ht (polynomiallyBounded_add (polynomiallyBounded_const 1) ht))
        (polynomiallyBounded_add (polynomiallyBounded_mul hell hr)
          (polynomiallyBounded_add hcontrolCoins (polynomiallyBounded_const 1))))))
  · exact polynomiallyBounded_const 1
  · simp only [ResponseCircuit.gates]
    exact polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul hell hg) hcontrolGates) (polynomiallyBounded_const 16)

include hbase hell ht ha hc0 hg0 hq0 hc1 hg1 hq1 in
theorem uniform_coordinate_bound [∀ N, NeZero (ell N)] :
    ∃ bound : Monomial, ∀ N (j : Fin (ell N)),
      measuredResource (ResponseCircuit.primitive (base N) (source0 N) (source1 N) j) ≤ bound.eval N := by
  classical
  have hm (N : Nat) : ∃ j : Fin (ell N), ∀ i : Fin (ell N),
      measuredResource (ResponseCircuit.primitive (base N) (source0 N) (source1 N) i) ≤
        measuredResource (ResponseCircuit.primitive (base N) (source0 N) (source1 N) j) := by
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin (ell N) => measuredResource (ResponseCircuit.primitive (base N) (source0 N) (source1 N) i)) Finset.univ_nonempty
    exact ⟨j,fun i => hj i (Finset.mem_univ i)⟩
  let choose := fun N => Classical.choose (hm N)
  obtain ⟨bound,hbound⟩ := polynomial_family base source0 source1 hbase hell ht ha hc0 hg0 hq0 hc1 hg1 hq1 choose
  exact ⟨bound,fun N j => (Classical.choose_spec (hm N) j).trans (hbound N)⟩

end NuSeal.NativeCCA.ResponseResources
