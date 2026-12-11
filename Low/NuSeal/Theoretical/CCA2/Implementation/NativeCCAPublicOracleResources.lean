import Theoretical.CCA2.Implementation.NativeCCAPublicOracleCircuit

set_option backward.isDefEq.respectTransparency false

/-! Polynomial closure for the actual four-domain native transitions and
the stateful NAND adversaries that call them. All prices come from generated
circuits, including the complete original word-encryption subprogram.
-/
namespace NuSeal.NativeCCA.PublicOracleResources
open ClassicalOracleBackend WrapperResources PublicOracleWiring

theorem replyWidth_le (g t : Nat) (op : Domain) : replyWidth g t op ≤ g+t+1 := by
  cases op <;> simp [replyWidth] <;> omega

theorem extra_le (op : Domain) : extra op ≤ 1 := by cases op <;> decide

section Family
variable {p c : Nat → Nat} (base : ∀ N, Primitive (p N+1) (c N)) (ell t : Nat → Nat)
  (hbase : PolynomialFamily base) (hell : PolynomiallyBounded ell) (ht : PolynomiallyBounded t)

include hbase hell ht in
theorem public_widths :
    PolynomiallyBounded p ∧ PolynomiallyBounded (fun N => CachedRowFactory.bundleWidth (base N) (ell N) (t N)) ∧
      PolynomiallyBounded (fun N => valueWidth (base N) (ell N) (t N)) ∧
      PolynomiallyBounded (fun N => (ell N)*(base N).circuit.gates) := by
  have hres : PolynomiallyBounded (fun N => measuredResource (base N)) := hbase
  have hp : PolynomiallyBounded p := polynomiallyBounded_of_le hres (fun N => by dsimp [measuredResource]; omega)
  have hc : PolynomiallyBounded c := polynomiallyBounded_of_le hres (fun N => by dsimp [measuredResource]; omega)
  have hr : PolynomiallyBounded (fun N => (base N).coins) := polynomiallyBounded_of_le hres (fun N => by dsimp [measuredResource]; omega)
  have hg : PolynomiallyBounded (fun N => (base N).circuit.gates) := polynomiallyBounded_of_le hres (fun N => by dsimp [measuredResource]; omega)
  have hbundle := polynomiallyBounded_add (polynomiallyBounded_mul hell hr)
    (polynomiallyBounded_add ht (polynomiallyBounded_add (polynomiallyBounded_const 1) (polynomiallyBounded_add ht ht)))
  exact ⟨hp,hbundle,polynomiallyBounded_add hbundle (polynomiallyBounded_mul hell hc),polynomiallyBounded_mul hell hg⟩

include hbase hell ht in
theorem polynomial_transitions (q : Nat → Nat) (op : Nat → Domain) (hq : PolynomiallyBounded q) :
    PolynomialFamily (fun N => PublicOracleCircuit.primitive (base N) (ell N) (t N) (q N) (op N)) := by
  obtain ⟨hp,hbundle,hvalue,henc⟩ := public_widths base ell t hbase hell ht
  have hrow := polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 1) hell) hvalue
  have hstate := polynomiallyBounded_add hp (polynomiallyBounded_mul hq hrow)
  have hextra := polynomiallyBounded_of_le (polynomiallyBounded_const 1) (fun N => extra_le (op N))
  have hi := polynomiallyBounded_add (polynomiallyBounded_const 1)
    (polynomiallyBounded_add (polynomiallyBounded_add hell hextra) hstate)
  have hcoins := polynomiallyBounded_add hbundle (polynomiallyBounded_const 1)
  have hG : PolynomiallyBounded (fun N => (ell N)*(base N).coins) :=
    polynomiallyBounded_of_le hbundle (fun N => by dsimp [CachedRowFactory.bundleWidth,OracleBundle.width]; omega)
  have hreply := polynomiallyBounded_of_le
    (polynomiallyBounded_add (polynomiallyBounded_add hG ht) (polynomiallyBounded_const 1))
    (fun N => replyWidth_le _ _ (op N))
  have ho := polynomiallyBounded_add hreply (polynomiallyBounded_add hp
    (polynomiallyBounded_mul (polynomiallyBounded_add hq (polynomiallyBounded_const 1)) hrow))
  have hlookup := polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_const 5)
      (polynomiallyBounded_mul hq (polynomiallyBounded_add
        (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 7) hell)
          (polynomiallyBounded_mul (polynomiallyBounded_const 8) hvalue)) (polynomiallyBounded_const 10))))
    (polynomiallyBounded_mul (polynomiallyBounded_const 2) hvalue)
  have hselect := polynomiallyBounded_of_le (polynomiallyBounded_mul (polynomiallyBounded_const 8) ht)
    (fun N => show (if op N = .auth then 8*t N else 0) ≤ 8*t N by split <;> omega)
  have hg := polynomiallyBounded_add (polynomiallyBounded_add henc hlookup) hselect
  apply polynomialFamily_of_dimensions
  · exact hi
  · exact hcoins
  · exact ho
  · simpa only [PublicOracleCircuit.primitive_gates] using hg

include hbase hell ht in
/-- The compiled family is actual NAND code. A single envelope covers every
syntactic transition index and all four operation choices, before fixing N. -/
theorem polynomial_public_attackers {inputs outputs : Nat → Nat}
    (attack : ∀ N, EncodedOracleDAG.Circuit (PublicOracleCircuit.signature (base N) (ell N) (t N)) (inputs N) (outputs N))
    (hi : PolynomiallyBounded inputs) (ho : PolynomiallyBounded outputs)
    (hc : PolynomiallyBounded (fun N => (attack N).program.constants))
    (hg : PolynomiallyBounded (fun N => (attack N).program.gates))
    (hq : PolynomiallyBounded (fun N => (attack N).program.calls)) :
    PolynomialFamily (fun N => StatefulBackend.compiledPrimitive
      (PublicOracleCircuit.implementation (base N) (ell N) (t N)) (attack N)) := by
  obtain ⟨hp,hbundle,hvalue,henc⟩ := public_widths base ell t hbase hell ht
  let gateBound := fun N => (ell N)*(base N).circuit.gates+
    (5+(attack N).program.calls*(7*ell N+8*valueWidth (base N) (ell N) (t N)+10)+
      2*valueWidth (base N) (ell N) (t N))+8*t N
  have hlookup := polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_const 5)
      (polynomiallyBounded_mul hq (polynomiallyBounded_add
        (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 7) hell)
          (polynomiallyBounded_mul (polynomiallyBounded_const 8) hvalue)) (polynomiallyBounded_const 10))))
    (polynomiallyBounded_mul (polynomiallyBounded_const 2) hvalue)
  have hb : PolynomiallyBounded gateBound := polynomiallyBounded_add
    (polynomiallyBounded_add henc hlookup) (polynomiallyBounded_mul (polynomiallyBounded_const 8) ht)
  have hs : PolynomiallyBounded (fun N => stateWidth (base N) (ell N) (t N) 0) := by
    simpa only [stateWidth,Nat.zero_mul,Nat.add_zero] using hp
  apply StatefulBackend.polynomial_compiled_family
    (fun N => PublicOracleCircuit.implementation (base N) (ell N) (t N)) attack
    (fun N => coins (base N) (ell N) (t N)) gateBound hi hs ho hc hg hq
    (polynomiallyBounded_add hbundle (polynomiallyBounded_const 1)) hb
  · intro N q hq op
    exact le_rfl
  · intro N q hq op
    change Domain at op
    change (PublicOracleCircuit.primitive (base N) (ell N) (t N) q op).circuit.gates ≤ gateBound N
    rw [PublicOracleCircuit.primitive_gates]
    have hlast : (if op = .auth then 8*t N else 0) ≤ 8*t N := by split <;> omega
    exact add_le_add
      (add_le_add le_rfl (add_le_add (add_le_add le_rfl (Nat.mul_le_mul_right _ hq)) le_rfl)) hlast

end Family
end NuSeal.NativeCCA.PublicOracleResources
