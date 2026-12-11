import Theoretical.Source.SeededSourceMapMenu

/-! Small compatibility facts for the public support language and the native
polynomial resource fields. No circuit realization or source promise is assumed. -/
namespace NuSeal.Exploration.SeededSourceMapCompatibility
open NandArithmetic WrapperResources

theorem member_iff_eval {r k cap : Nat} (f : GarblingCircuit.Bounded (1+r) k cap)
    (key : Fin k → Bool) :
    OTSupportReduction.Member (OTSupportReduction.supportInstance f key) ↔
      ∃ tape : Fin r → Bool, f.val.eval (Fin.append (fun _ : Fin 1 => false) tape)=key := by
  rw [OTSupportReduction.member_instance_iff]
  rfl

theorem power_cost_polynomial (n : Nat → Nat) (hn : PolynomiallyBounded n) (C d : Nat) :
    PolynomiallyBounded (fun lam=>C*(n lam)^d) := by
  have houter : PolynomiallyBounded (fun u=>C*u^d) :=
    ⟨⟨C,d⟩,fun u=>Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega : u≤u+1) d)⟩
  exact polynomiallyBounded_comp (f := fun u=>C*u^d) (g := n) houter hn

theorem circuit_size_polynomial (r k : Nat → Nat)
    (f : ∀ lam,Circuit (1+r lam) (k lam))
    (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded k)
    (hg : PolynomiallyBounded (fun lam=>(f lam).gates)) :
    PolynomiallyBounded (fun lam=>(f lam).gates+(f lam).wires+k lam+2) := by
  have hw : PolynomiallyBounded (fun lam=>(f lam).wires) := by
    apply polynomiallyBounded_of_le
      (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 1) hr) hg)
    intro lam
    exact le_of_eq (f lam).program.wire_count
  exact polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add hg hw) hk) (polynomiallyBounded_const 2)

end NuSeal.Exploration.SeededSourceMapCompatibility
#print axioms NuSeal.Exploration.SeededSourceMapCompatibility.member_iff_eval
#print axioms NuSeal.Exploration.SeededSourceMapCompatibility.circuit_size_polynomial
