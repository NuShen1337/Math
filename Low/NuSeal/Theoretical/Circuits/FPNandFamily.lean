import Theoretical.Circuits.FPNandMachine
import Theoretical.Circuits.FPNandBundle
import Theoretical.Circuits.FPNandPolynomial

/-!
# Every FP function has whole-output polynomial-size actual NuSeal NAND circuits

The family is nonuniform. There is one shared output-bit decider, one time
polynomial, and one polynomial output width. All coordinates at a given length
use the same horizon. The explicit budget includes unary-index length,
self-delimiting pairing overhead, unrolling, NAND conversion and replication.
-/
namespace NuSeal.Exploration.FPNand
open Complexity CircuitUnrolling
open NuSeal.NandArithmetic

/-- One common horizon for all output coordinates at each original input length. -/
noncomputable def wholeCircuit {k : Nat} (tm : TM k) (p m : Polynomial Nat) (n : Nat) :
    NuSeal.NandArithmetic.Circuit (n + 1) (m.eval n) :=
  NuSeal.NandArithmetic.Circuit.bundle (fun j =>
    bitCircuit tm (p.eval (2*n + 2 + m.eval n)) n j.val)

 theorem wholeCircuit_eval {k : Nat} {tm : TM k} {f : List Bool → List Bool}
    {p : Polynomial Nat} (hdec : tm.DecidesInTime (outputBitLanguage f) p.eval)
    (m : Polynomial Nat) (n : Nat) (input : Fin (n+1) → Bool) (j : Fin (m.eval n)) :
    (wholeCircuit tm p m n).eval input j =
      (f (List.ofFn (fun i : Fin n => input i.castSucc)))[j.val]?.getD false := by
  rw [wholeCircuit, NuSeal.NandArithmetic.Circuit.eval_bundle]
  apply bitCircuit_decides hdec
  exact NuSeal.FPNandPolynomial.eval_mono p (by omega)

 theorem wholeCircuit_gates_le {k : Nat} (tm : TM k) (p m : Polynomial Nat) (n : Nat) :
    (wholeCircuit tm p m n).gates ≤
      (NuSeal.FPNandPolynomial.bundleBudget (acceptanceSizeCoeff tm.toNTM) p m).eval n := by
  rw [NuSeal.FPNandPolynomial.eval_bundleBudget]
  exact NuSeal.NandArithmetic.Circuit.gates_bundle_le _ (fun j =>
    gates_bitCircuit_le tm (p.eval (2*n+2+m.eval n)) n j.val)

/-- The supplied extra wire can carry either bit and never affects the output. -/
 theorem wholeCircuit_eval_seed {k : Nat} {tm : TM k} {f : List Bool → List Bool}
    {p : Polynomial Nat} (hdec : tm.DecidesInTime (outputBitLanguage f) p.eval)
    (m : Polynomial Nat) (n : Nat) (x : Fin n → Bool) (seed : Bool) (j : Fin (m.eval n)) :
    (wholeCircuit tm p m n).eval (Fin.lastCases seed x) j =
      (f (List.ofFn x))[j.val]?.getD false := by
  simpa using wholeCircuit_eval hdec m n (Fin.lastCases seed x) j

/-- Polynomial-width output bundling using one decider and one time polynomial. -/
 theorem fp_fixed_width_family {f : List Bool → List Bool} (hf : f ∈ FP)
    (m : Polynomial Nat) :
    ∃ (q : Polynomial Nat) (A d : Nat)
      (family : (n : Nat) → NuSeal.NandArithmetic.Circuit (n+1) (m.eval n)),
      (∀ n (input : Fin (n+1) → Bool) (j : Fin (m.eval n)),
        (family n).eval input j =
          (f (List.ofFn (fun i : Fin n => input i.castSucc)))[j.val]?.getD false) ∧
      (∀ n, (family n).gates ≤ q.eval n) ∧
      (∀ n, q.eval n ≤ A * (n+1)^d) := by
  obtain ⟨k, tm, p, hdec⟩ := mem_P_iff_decidesInTime_polynomial.mp
    (outputBitLanguage_mem_P hf)
  let q := NuSeal.FPNandPolynomial.bundleBudget (acceptanceSizeCoeff tm.toNTM) p m
  refine ⟨q, NuSeal.FPNandPolynomial.coefficientSum q, q.natDegree,
    wholeCircuit tm p m, ?_, ?_, ?_⟩
  · exact wholeCircuit_eval hdec m
  · exact wholeCircuit_gates_le tm p m
  · exact NuSeal.FPNandPolynomial.eval_le_coefficientSum_mul_succ_pow q

/-- Every FP function has an actual NAND family containing its whole output,
padded with false to one fixed polynomial width. The gate bound holds at every
length, including zero, and for every value of the extra seed input. -/
 theorem fp_has_polynomial_nand_family {f : List Bool → List Bool} (hf : f ∈ FP) :
    ∃ (m q : Polynomial Nat) (A d : Nat)
      (family : (n : Nat) → NuSeal.NandArithmetic.Circuit (n+1) (m.eval n)),
      (∀ x, (f x).length ≤ m.eval x.length) ∧
      (∀ n (input : Fin (n+1) → Bool) (j : Fin (m.eval n)),
        (family n).eval input j =
          (f (List.ofFn (fun i : Fin n => input i.castSucc)))[j.val]?.getD false) ∧
      (∀ n, (family n).gates ≤ q.eval n) ∧
      (∀ n, q.eval n ≤ A * (n+1)^d) := by
  obtain ⟨m, hm⟩ := Cobham.output_length_poly_of_mem_FP hf
  obtain ⟨q, A, d, family, heval, hgates, hq⟩ := fp_fixed_width_family hf m
  exact ⟨m, q, A, d, family, hm, heval, hgates, hq⟩

/-- Direct power-bound endpoint, expressed on arbitrary input strings and seeds. -/
 theorem fp_has_whole_output_nand_family {f : List Bool → List Bool} (hf : f ∈ FP) :
    ∃ (m : Polynomial Nat) (A d : Nat)
      (family : (n : Nat) → NuSeal.NandArithmetic.Circuit (n+1) (m.eval n)),
      (∀ x, (f x).length ≤ m.eval x.length) ∧
      (∀ (x : List Bool) (seed : Bool) (j : Fin (m.eval x.length)),
        (family x.length).eval (Fin.lastCases seed x.get) j =
          (f x)[j.val]?.getD false) ∧
      (∀ n, (family n).gates ≤ A * (n+1)^d) := by
  obtain ⟨m, q, A, d, family, hm, heval, hgates, hq⟩ :=
    fp_has_polynomial_nand_family hf
  refine ⟨m, A, d, family, hm, ?_, fun n => (hgates n).trans (hq n)⟩
  intro x seed j
  simpa only [Fin.lastCases_castSucc, List.ofFn_get] using
    heval x.length (Fin.lastCases seed x.get) j

end NuSeal.Exploration.FPNand
