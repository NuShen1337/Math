import Theoretical.CCA2.Games.NativeCCAResponseOriginal
import Theoretical.Transfer.Classical.EncodedINDClassicalLaws

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! Place the actual ciphertext-only response into the existing ordinary
two-stage native IND/source interface. The first stage chooses 0 and 1 and
has no retained state; the second is literally the given response primitive.
-/
namespace NuSeal.NativeCCA.ResponseINDAdapter
open EncodedOracleDAG ClassicalOracleBackend FiniteRealLaw WrapperResources

def first (p : Nat) : Primitive p 2 :=
  ⟨1,((Gates.constant false).relabel (fun _ : Fin 1 => (0 : Fin 1).natAdd p)).fanout
    ((Gates.constant true).relabel (fun _ : Fin 1 => (0 : Fin 1).natAdd p))⟩

def adversary {p c : Nat} (response : Primitive (p+c) 1) : EncodedINDClassical.Adversary p c 0 := ⟨first p,response⟩

theorem first_run {p : Nat} (pub : Bits p) (tape : Bits 1) : (first p).run pub tape = ![false,true] := by
  change ((Gates.constant false).relabel _ |>.fanout ((Gates.constant true).relabel _)).eval (Fin.append pub tape) = _
  rw [NandArithmetic.Circuit.eval_fanout]
  have hf : ((Gates.constant false).relabel (fun _ : Fin 1 => (0 : Fin 1).natAdd p)).eval (Fin.append pub tape) = fun _ : Fin 1 => false := by funext i; simp
  have ht : ((Gates.constant true).relabel (fun _ : Fin 1 => (0 : Fin 1).natAdd p)).eval (Fin.append pub tape) = fun _ : Fin 1 => true := by funext i; simp
  rw [hf,ht]
  funext i
  fin_cases i <;> rfl

theorem first_law {p : Nat} (pub : Bits p) : (first p).law pub = pure ![false,true] := by
  apply eq_of_expect_eq
  intro test
  simp only [Primitive.law,expect_map,first_run,expect_const,expect_pure]

theorem second_input {p c : Nat} (response : Primitive (p+c) 1) (pub : Bits p) (retained : Bits (2+0)) (cipher : Bits c) :
    (adversary response).secondInput pub retained cipher = Fin.append pub cipher := by
  have he : (fun i : Fin 0 => retained (i.natAdd 2)) = Fin.elim0 := Subsingleton.elim _ _
  have hp : Fin.append pub (fun i : Fin 0 => retained (i.natAdd 2)) = pub := by
    rw [he]
    funext i
    exact SeedMembership.append_empty pub i
  change Fin.append (Fin.append pub (fun i : Fin 0 => retained (i.natAdd 2))) cipher = _
  rw [hp]

theorem ind_law {p c : Nat} (response : Primitive (p+c) 1) (pub : Bits p) (enc : Bool → FiniteRealLaw (Bits c)) (branch : Bool) :
    (adversary response).indLaw pub enc branch =
      (enc branch).bind (fun cipher => (response.law (Fin.append pub cipher)).map (fun out => out (0 : Fin 1))) := by
  apply eq_of_expect_eq
  intro test
  have hf : (adversary response).first.law pub = pure ![false,true] := first_law pub
  simp only [EncodedINDClassical.Adversary.indLaw,hf,expect_bind,expect_pure,
    EncodedINDClassical.Adversary.secondLaw,expect_map,second_input]
  cases branch <;> rfl

theorem polynomial {p c : Nat → Nat} (response : ∀ N, Primitive (p N+c N) 1) (hresponse : PolynomialFamily response) :
    EncodedINDClassical.Adversary.Polynomial (fun N => adversary (response N)) := by
  have hp : PolynomiallyBounded p := polynomiallyBounded_of_le hresponse (fun N => by dsimp [measuredResource]; omega)
  have hc : PolynomiallyBounded c := polynomiallyBounded_of_le hresponse (fun N => by dsimp [measuredResource]; omega)
  refine ⟨hp,hc,polynomiallyBounded_const 0,?_,hresponse⟩
  apply polynomialFamily_of_dimensions
  · exact hp
  · exact polynomiallyBounded_const 1
  · exact polynomiallyBounded_const 2
  · have he (N : Nat) : (first (p N)).circuit.gates = 5 := by simp [first,Gates.constantCost]
    simpa only [adversary,he] using (polynomiallyBounded_const 5)

theorem actual_bitLaw {p c ell t a s : Nat} (base : Primitive (p+1) c)
    (source0 : SamplingTwoStage.First base ell t (p+a) s) (source1 : SamplingTwoStage.Second base ell t (p+a) s)
    (keys : FiniteRealLaw (Bits p)) (j : Fin ell) (branch : Bool) :
    ResponseGame.bitLaw base source0 source1 keys j branch =
      keys.bind (fun pub => (adversary (ResponseCircuit.primitive base source0 source1 j)).indLaw pub
        (fun b => base.law (Fin.append pub (fun _ : Fin 1 => b))) branch) := by
  simp_rw [ind_law]
  rfl

theorem actual_polynomial {p c ell t a s : Nat → Nat} (base : ∀ N, Primitive (p N+1) (c N))
    (source0 : ∀ N, SamplingTwoStage.First (base N) (ell N) (t N) (p N+a N) (s N))
    (source1 : ∀ N, SamplingTwoStage.Second (base N) (ell N) (t N) (p N+a N) (s N))
    (hbase : PolynomialFamily base) (hell : PolynomiallyBounded ell) (ht : PolynomiallyBounded t) (ha : PolynomiallyBounded a)
    (hc0 : PolynomiallyBounded (fun N => (source0 N).program.constants))
    (hg0 : PolynomiallyBounded (fun N => (source0 N).program.gates))
    (hq0 : PolynomiallyBounded (fun N => (source0 N).program.calls))
    (hc1 : PolynomiallyBounded (fun N => (source1 N).program.constants))
    (hg1 : PolynomiallyBounded (fun N => (source1 N).program.gates))
    (hq1 : PolynomiallyBounded (fun N => (source1 N).program.calls))
    (coordinate : ∀ N, Fin (ell N)) :
    EncodedINDClassical.Adversary.Polynomial (fun N => adversary (ResponseCircuit.primitive (base N) (source0 N) (source1 N) (coordinate N))) := by
  apply polynomial
  exact ResponseResources.polynomial_family base source0 source1 hbase hell ht ha hc0 hg0 hq0 hc1 hg1 hq1 coordinate

end NuSeal.NativeCCA.ResponseINDAdapter
