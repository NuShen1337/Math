import Theoretical.Circuits.FPNandPredicate
import Theoretical.Source.SupportCNFBridgeSeeded

/-! Compile a polynomial-time bit query at many public constant/projection
query templates. One predicate machine and polynomial are fixed before the
key width, number of outputs, public templates and template-length bound.
All input preparation, output replication and gates are explicitly charged. -/
namespace NuSeal.Exploration.PredicateTemplates
open Complexity Compiler NandArithmetic SupportCNFBridge

/-- Materialize a query and one false seed using only three shared NANDs. -/
def inputs {k : Nat} (template : List (BitSource k)) : Circuit (k+1) (template.length+1) :=
  ⟨_,seededConstantStage k,Fin.lastCases (.constant false : BitSource k).seededWire
    (fun i => (template.get i).seededWire)⟩

@[simp] theorem inputs_gates {k : Nat} (template : List (BitSource k)) :
    (inputs template).gates=3 := rfl

theorem inputs_eval {k : Nat} (template : List (BitSource k)) (key : Fin (k+1) → Bool) :
    List.ofFn (fun i : Fin template.length => (inputs template).eval key i.castSucc) =
      template.map (BitSource.eval (fun i => key i.castSucc)) := by
  simp only [inputs,NuSeal.NandArithmetic.Circuit.eval,Fin.lastCases_castSucc,BitSource.eval_seededWire]
  change List.ofFn ((BitSource.eval (fun i => key i.castSucc)) ∘ template.get)=_
  rw [←List.map_ofFn,List.ofFn_get]

/-- Every member keeps the original input wires; only its public query changes. -/
def queries (family : ∀ n,Circuit (n+1) 1) {k m : Nat}
    (templates : Fin m → List (BitSource k)) : Circuit (k+1) m :=
  Circuit.bundle (fun i => (inputs (templates i)).comp (family (templates i).length))

theorem queries_eval {R : List Bool → Prop} [DecidablePred R]
    (family : ∀ n,Circuit (n+1) 1)
    (heval : ∀ n (x : Fin (n+1) → Bool), (family n).eval x 0 =
      decide (R (List.ofFn (fun i : Fin n => x i.castSucc))))
    {k m : Nat} (templates : Fin m → List (BitSource k))
    (key : Fin (k+1) → Bool) (i : Fin m) :
    (queries family templates).eval key i =
      decide (R ((templates i).map (BitSource.eval (fun i => key i.castSucc)))) := by
  rw [queries,Circuit.eval_bundle,Circuit.eval_comp,heval,inputs_eval]

theorem queries_gates_le (family : ∀ n,Circuit (n+1) 1) (A d : Nat)
    (hgates : ∀ n,(family n).gates≤A*(n+1)^d)
    {k m : Nat} (templates : Fin m → List (BitSource k)) (L : Nat)
    (hL : ∀ i,(templates i).length≤L) :
    (queries family templates).gates≤m*(3+A*(L+1)^d) := by
  apply Circuit.gates_bundle_le
  intro i
  rw [Circuit.gates_comp,inputs_gates]
  exact Nat.add_le_add_left ((hgates _).trans (Nat.mul_le_mul_left A
    (Nat.pow_le_pow_left (Nat.add_le_add_right (hL i) 1) d))) 3

/-- Actual NAND realization of every public template family. Neither circuit
existence nor a resource promise for the desired query map is postulated. -/
theorem compile_global_predicate {R : List Bool → Prop} [DecidablePred R]
    (hR : FPPred R) :
    ∃ A d : Nat, ∀ (k m : Nat) (templates : Fin m → List (BitSource k)) (L : Nat),
      (∀ i,(templates i).length≤L) →
      ∃ c : Circuit (k+1) m,
        (∀ (key : Fin (k+1) → Bool) (i : Fin m), c.eval key i =
          decide (R ((templates i).map (BitSource.eval (fun j => key j.castSucc))))) ∧
        c.gates≤m*(3+A*(L+1)^d) := by
  obtain ⟨A,d,family,heval,hgates⟩ := FPNand.fpPred_single_output_nand_family_raw hR
  exact ⟨A,d,fun k m templates L hL =>
    ⟨queries family templates,queries_eval family heval templates,
      queries_gates_le family A d hgates templates L hL⟩⟩

/-- Monomial accounting for a polynomial number of polynomial-length queries. -/
theorem query_budget_polynomial (A d C p D q n m L : Nat) (hn : 1≤n)
    (hm : m≤C*n^p) (hL : L≤D*n^q) :
    m*(3+A*(L+1)^d)≤C*(3+A*(D+1)^d)*n^(p+q*d) := by
  have hnq : 1≤n^q := Nat.one_le_pow _ _ hn
  have hnd : 1≤n^(q*d) := Nat.one_le_pow _ _ hn
  have hl : L+1≤(D+1)*n^q := by nlinarith
  have hd : (L+1)^d≤(D+1)^d*n^(q*d) := by
    simpa only [mul_pow,←pow_mul] using Nat.pow_le_pow_left hl d
  have hinner : 3+A*(L+1)^d≤(3+A*(D+1)^d)*n^(q*d) := by
    have h := Nat.mul_le_mul_left A hd
    nlinarith
  calc
    m*(3+A*(L+1)^d)≤(C*n^p)*((3+A*(D+1)^d)*n^(q*d)) := Nat.mul_le_mul hm hinner
    _=C*(3+A*(D+1)^d)*n^(p+q*d) := by rw [pow_add]; ring

/-- Uniform monomial bound for arbitrary public template families. The output
circuits are actually built by `queries`, rather than assumed to exist. -/
theorem compile_polynomial_templates {R : List Bool → Prop} [DecidablePred R]
    (hR : FPPred R) (C p D q : Nat) :
    ∃ A d : Nat, ∀ (n k m : Nat) (templates : Fin m → List (BitSource k)),
      1≤n → m≤C*n^p → (∀ i,(templates i).length≤D*n^q) →
      ∃ c : Circuit (k+1) m,
        (∀ (key : Fin (k+1) → Bool) (i : Fin m), c.eval key i =
          decide (R ((templates i).map (BitSource.eval (fun j => key j.castSucc))))) ∧
        c.gates≤A*n^d := by
  obtain ⟨A,d,hcompile⟩ := compile_global_predicate hR
  refine ⟨C*(3+A*(D+1)^d),p+q*d,?_⟩
  intro n k m templates hn hm hL
  obtain ⟨c,he,hg⟩ := hcompile k m templates (D*n^q) hL
  exact ⟨c,he,hg.trans (query_budget_polynomial A d C p D q n m (D*n^q) hn hm le_rfl)⟩

end NuSeal.Exploration.PredicateTemplates
#print axioms NuSeal.Exploration.PredicateTemplates.compile_global_predicate

#print axioms NuSeal.Exploration.PredicateTemplates.compile_polynomial_templates
