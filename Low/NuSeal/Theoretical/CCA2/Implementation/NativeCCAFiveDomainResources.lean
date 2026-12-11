import Theoretical.CCA2.Implementation.NativeCCAFiveDomainCircuit

set_option backward.isDefEq.respectTransparency false

/-! Uniform measured resource envelope for every operation of the merged
native CCA simulator, including its read-only full-challenge context.
-/
namespace NuSeal.NativeCCA.FiveDomainResources
open ClassicalOracleBackend WrapperResources FiveDomainWiring

section Family
variable {p c : Nat → Nat} (base : ∀ N, Primitive (p N+1) (c N)) (ell t : Nat → Nat)
  (hbase : PolynomialFamily base) (hell : PolynomiallyBounded ell) (ht : PolynomiallyBounded t)

include hbase hell ht in
theorem widths :
    PolynomiallyBounded p ∧ PolynomiallyBounded (fun N => coreWidth (base N) (ell N)) ∧
      PolynomiallyBounded (fun N => contextWidth (base N) (ell N) (t N)) ∧
      PolynomiallyBounded (fun N => PublicOracleWiring.valueWidth (base N) (ell N) (t N)) ∧
      PolynomiallyBounded (fun N => CachedRowFactory.bundleWidth (base N) (ell N) (t N)) ∧
      PolynomiallyBounded (fun N => (ell N)*(base N).circuit.gates) := by
  obtain ⟨hp,hbundle,hvalue,henc⟩ := PublicOracleResources.public_widths base ell t hbase hell ht
  have hres : PolynomiallyBounded (fun N => measuredResource (base N)) := hbase
  have hc : PolynomiallyBounded c := polynomiallyBounded_of_le hres (fun N => by dsimp [measuredResource]; omega)
  have hcore := polynomiallyBounded_mul hell hc
  have hctx := polynomiallyBounded_add (polynomiallyBounded_const 1)
    (polynomiallyBounded_add hcore (polynomiallyBounded_add ht (polynomiallyBounded_add (polynomiallyBounded_const 1) ht)))
  exact ⟨hp,hcore,hctx,hvalue,hbundle,henc⟩

theorem arity_le {P C : Nat} (b : Primitive (P+1) C) (l T : Nat) (op : Op) :
    arity b l T op ≤ l+1+cipherWidth b l T := by
  cases op with
  | inl op =>
    have h := PublicOracleResources.extra_le op
    simp only [arity,PublicOracleWiring.arity]
    omega
  | inr op => simp only [arity]; omega

theorem reply_le {P C : Nat} (b : Primitive (P+1) C) (l T : Nat) (op : Op) :
    replyWidth b l T op ≤ l*b.coins+T+2 := by
  cases op with
  | inl op =>
    have h := PublicOracleResources.replyWidth_le (l*b.coins) T op
    simp only [replyWidth]
    omega
  | inr op => simp only [replyWidth]; omega

theorem coins_le {P C : Nat} (b : Primitive (P+1) C) (l T q : Nat) (op : Op) :
    (FiveDomainCircuit.primitive b l T q op).coins ≤ CachedRowFactory.bundleWidth b l T+1 := by
  cases op with
  | inl op => exact le_rfl
  | inr op => change 1 ≤ _; omega

def gateBound {P C : Nat} (b : Primitive (P+1) C) (l T q : Nat) : Nat :=
  l*b.circuit.gates+(5+q*(7*l+8*PublicOracleWiring.valueWidth b l T+10)+2*PublicOracleWiring.valueWidth b l T)+8*T+
    (21+q*(7*(l*C)+22*T+18)+7*TableLogic.cipherWidth (l*C) T)

theorem gates_le {P C : Nat} (b : Primitive (P+1) C) (l T q : Nat) (op : Op) :
    (FiveDomainCircuit.primitive b l T q op).circuit.gates ≤ gateBound b l T q := by
  cases op with
  | inl op =>
    rw [FiveDomainCircuit.public_gates,PublicOracleCircuit.primitive_gates]
    have hs : (if op = PublicOracleWiring.Domain.auth then 8*T else 0) ≤ 8*T := by split <;> omega
    dsimp [gateBound]
    omega
  | inr op =>
    cases op
    rw [FiveDomainCircuit.decrypt_gates]
    dsimp [gateBound]
    omega

theorem gateBound_mono {P C : Nat} (b : Primitive (P+1) C) (l T q q' : Nat) (hq : q ≤ q') :
    gateBound b l T q ≤ gateBound b l T q' := by
  dsimp [gateBound]
  have hp := Nat.mul_le_mul_right (7*l+8*PublicOracleWiring.valueWidth b l T+10) hq
  have hd := Nat.mul_le_mul_right (7*(l*C)+22*T+18) hq
  omega

include hbase hell ht in
theorem polynomial_transitions (q : Nat → Nat) (op : Nat → Op) (hq : PolynomiallyBounded q) :
    PolynomialFamily (fun N => FiveDomainCircuit.primitive (base N) (ell N) (t N) (q N) (op N)) := by
  obtain ⟨hp,hcore,hctx,hvalue,hbundle,henc⟩ := widths base ell t hbase hell ht
  have hcw : PolynomiallyBounded (fun N => cipherWidth (base N) (ell N) (t N)) :=
    polynomiallyBounded_add hcore (polynomiallyBounded_add ht (polynomiallyBounded_add (polynomiallyBounded_const 1) ht))
  have hrow := polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 1) hell) hvalue
  have hstate := polynomiallyBounded_add hctx (polynomiallyBounded_add hp (polynomiallyBounded_mul hq hrow))
  have harg := polynomiallyBounded_of_le
    (polynomiallyBounded_add (polynomiallyBounded_add hell (polynomiallyBounded_const 1)) hcw)
    (fun N => arity_le (base N) (ell N) (t N) (op N))
  have hG := polynomiallyBounded_of_le hbundle (fun N => show ell N*(base N).coins ≤ _ by
    dsimp [CachedRowFactory.bundleWidth,OracleBundle.width]
    omega)
  have hreply := polynomiallyBounded_of_le
    (polynomiallyBounded_add (polynomiallyBounded_add hG ht) (polynomiallyBounded_const 2))
    (fun N => reply_le (base N) (ell N) (t N) (op N))
  have hcoin := polynomiallyBounded_of_le (polynomiallyBounded_add hbundle (polynomiallyBounded_const 1))
    (fun N => coins_le (base N) (ell N) (t N) (q N) (op N))
  have hbound : PolynomiallyBounded (fun N => gateBound (base N) (ell N) (t N) (q N)) := by
    unfold gateBound
    repeat first
      | assumption
      | apply polynomiallyBounded_add
      | apply polynomiallyBounded_mul
      | exact polynomiallyBounded_const _
  have hg := polynomiallyBounded_of_le hbound (fun N => gates_le (base N) (ell N) (t N) (q N) (op N))
  apply polynomialFamily_of_dimensions
  · exact polynomiallyBounded_add (polynomiallyBounded_const 1) (polynomiallyBounded_add harg hstate)
  · exact hcoin
  · exact polynomiallyBounded_add hreply (polynomiallyBounded_add hctx
      (polynomiallyBounded_add hp (polynomiallyBounded_mul (polynomiallyBounded_add hq (polynomiallyBounded_const 1)) hrow)))
  · exact hg

include hbase hell ht in
theorem polynomial_attackers {inputs outputs : Nat → Nat}
    (attack : ∀ N, EncodedOracleDAG.Circuit (FiveDomainCircuit.signature (base N) (ell N) (t N)) (inputs N) (outputs N))
    (hi : PolynomiallyBounded inputs) (ho : PolynomiallyBounded outputs)
    (hc : PolynomiallyBounded (fun N => (attack N).program.constants))
    (hg : PolynomiallyBounded (fun N => (attack N).program.gates))
    (hq : PolynomiallyBounded (fun N => (attack N).program.calls)) :
    PolynomialFamily (fun N => StatefulBackend.compiledPrimitive
      (FiveDomainCircuit.implementation (base N) (ell N) (t N)) (attack N)) := by
  obtain ⟨hp,hcore,hctx,hvalue,hbundle,henc⟩ := widths base ell t hbase hell ht
  have hcw : PolynomiallyBounded (fun N => cipherWidth (base N) (ell N) (t N)) :=
    polynomiallyBounded_add hcore (polynomiallyBounded_add ht (polynomiallyBounded_add (polynomiallyBounded_const 1) ht))
  have hb : PolynomiallyBounded (fun N => gateBound (base N) (ell N) (t N) (attack N).program.calls) := by
    unfold gateBound
    repeat first
      | assumption
      | apply polynomiallyBounded_add
      | apply polynomiallyBounded_mul
      | exact polynomiallyBounded_const _
  have hs : PolynomiallyBounded (fun N => stateWidth (base N) (ell N) (t N) 0) := by
    simpa only [stateWidth,PublicOracleWiring.stateWidth,Nat.zero_mul,Nat.add_zero] using polynomiallyBounded_add hctx hp
  apply StatefulBackend.polynomial_compiled_family
    (fun N => FiveDomainCircuit.implementation (base N) (ell N) (t N)) attack
    (fun N => CachedRowFactory.bundleWidth (base N) (ell N) (t N)+1)
    (fun N => gateBound (base N) (ell N) (t N) (attack N).program.calls)
    hi hs ho hc hg hq (polynomiallyBounded_add hbundle (polynomiallyBounded_const 1)) hb
  · intro N q hq op
    change Op at op
    exact coins_le (base N) (ell N) (t N) q op
  · intro N q hq op
    change Op at op
    exact (gates_le (base N) (ell N) (t N) q op).trans (gateBound_mono (base N) (ell N) (t N) q _ hq)

end Family
end NuSeal.NativeCCA.FiveDomainResources
