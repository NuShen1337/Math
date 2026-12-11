import Theoretical.CCA2.Games.NativeCCAQueryController
import Theoretical.CCA2.Implementation.NativeCCAFiveDomainResources

set_option backward.isDefEq.respectTransparency false

/-! Measured native resources for the actual two-stage query controller.
All code, input/fair/output bits, stored NAND wires, literal control/advice
and TM2 time have one polynomial envelope before choosing any family member.
-/
namespace NuSeal.NativeCCA.ControllerResources
open ClassicalOracleBackend WrapperResources SamplingTwoStage FiveDomainResources

theorem shifted_coins {p c ell t n m : Nat} (base : Primitive (p+1) c) (offset : Nat)
    (source : EncodedOracleDAG.Circuit (Frontend.Sig base ell t) n m) :
    StatefulBackend.coins (SamplingLayout.implementation base ell t offset) source.program ≤
      source.program.calls*(CachedRowFactory.bundleWidth base ell t+1) := by
  apply StatefulBackend.coins_le
  intro q hq op
  change FiveDomainWiring.Op at op
  exact FiveDomainResources.coins_le base ell t (offset+q) op

theorem shifted_gates {p c ell t n m : Nat} (base : Primitive (p+1) c) (offset maximum : Nat)
    (source : EncodedOracleDAG.Circuit (Frontend.Sig base ell t) n m) (hmax : offset+source.program.calls ≤ maximum) :
    StatefulBackend.gateCount (SamplingLayout.implementation base ell t offset) source.program ≤
      3*source.program.constants+source.program.gates+source.program.calls*gateBound base ell t maximum := by
  apply StatefulBackend.gateCount_le
  intro q hq op
  change FiveDomainWiring.Op at op
  exact (FiveDomainResources.gates_le base ell t (offset+q) op).trans
    (FiveDomainResources.gateBound_mono base ell t (offset+q) maximum (by omega))

theorem polynomial_controller {p c ell t n s : Nat → Nat}
    (base : ∀ N, Primitive (p N+1) (c N))
    (source0 : ∀ N, First (base N) (ell N) (t N) (n N) (s N))
    (source1 : ∀ N, Second (base N) (ell N) (t N) (n N) (s N))
    (hbase : PolynomialFamily base) (hell : PolynomiallyBounded ell) (ht : PolynomiallyBounded t)
    (hn : PolynomiallyBounded n)
    (hc0 : PolynomiallyBounded (fun N => (source0 N).program.constants))
    (hg0 : PolynomiallyBounded (fun N => (source0 N).program.gates))
    (hq0 : PolynomiallyBounded (fun N => (source0 N).program.calls))
    (hc1 : PolynomiallyBounded (fun N => (source1 N).program.constants))
    (hg1 : PolynomiallyBounded (fun N => (source1 N).program.gates))
    (hq1 : PolynomiallyBounded (fun N => (source1 N).program.calls)) :
    PolynomialFamily (fun N => QueryController.primitive (base N) (source0 N) (source1 N)) := by
  obtain ⟨hp,hcore,hctx,hvalue,hbundle,henc⟩ := FiveDomainResources.widths base ell t hbase hell ht
  have hcw : PolynomiallyBounded (fun N => FiveDomainWiring.cipherWidth (base N) (ell N) (t N)) :=
    polynomiallyBounded_add hcore (polynomiallyBounded_add ht (polynomiallyBounded_add (polynomiallyBounded_const 1) ht))
  have htotal := polynomiallyBounded_add hq0 hq1
  have hpacket := polynomiallyBounded_add hbundle (polynomiallyBounded_const 1)
  have hr0 : PolynomiallyBounded (fun N => coins0 (source0 N)) :=
    polynomiallyBounded_of_le (polynomiallyBounded_mul hq0 hpacket) (fun N => shifted_coins (base N) 0 (source0 N))
  have hr1 : PolynomiallyBounded (fun N => coins1 (source0 N) (source1 N)) :=
    polynomiallyBounded_of_le (polynomiallyBounded_mul hq1 hpacket)
      (fun N => shifted_coins (base N) (count0 (source0 N)) (source1 N))
  have hbound : PolynomiallyBounded (fun N => gateBound (base N) (ell N) (t N)
      ((source0 N).program.calls+(source1 N).program.calls)) := by
    unfold gateBound
    repeat first
      | assumption
      | apply polynomiallyBounded_add
      | apply polynomiallyBounded_mul
      | exact polynomiallyBounded_const _
  have hb0 : PolynomiallyBounded (fun N => StatefulBackend.gateCount
      (SamplingLayout.implementation (base N) (ell N) (t N) 0) (source0 N).program) := by
    apply polynomiallyBounded_of_le
      (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 3) hc0) hg0)
        (polynomiallyBounded_mul hq0 hbound))
    intro N
    exact shifted_gates (base N) 0 _ (source0 N) (by omega)
  have hb1 : PolynomiallyBounded (fun N => StatefulBackend.gateCount
      (SamplingLayout.implementation (base N) (ell N) (t N) (count0 (source0 N))) (source1 N).program) := by
    apply polynomiallyBounded_of_le
      (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 3) hc1) hg1)
        (polynomiallyBounded_mul hq1 hbound))
    intro N
    exact shifted_gates (base N) (count0 (source0 N)) _ (source1 N) (by simp [count0])
  have hg : PolynomiallyBounded (fun N => (QueryController.primitive (base N) (source0 N) (source1 N)).circuit.gates) := by
    simp only [QueryController.primitive,QueryController.gates,QueryController.q,count0,Nat.zero_add]
    exact polynomiallyBounded_add
      (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 10) hb0) hb1)
      (polynomiallyBounded_mul htotal
        (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 7) hell) (polynomiallyBounded_const 10)))
  apply polynomialFamily_of_dimensions
  · exact polynomiallyBounded_add hell (polynomiallyBounded_add hp (polynomiallyBounded_add hn hcw))
  · exact polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 1) hr0)
      (polynomiallyBounded_add (polynomiallyBounded_const 1) hr1)
  · exact polynomiallyBounded_const 1
  · exact hg

end NuSeal.NativeCCA.ControllerResources
