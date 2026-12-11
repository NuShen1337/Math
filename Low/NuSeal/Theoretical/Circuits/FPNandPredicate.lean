import Theoretical.Circuits.FPNandFamily

/-!
# Polynomial-size, single-output NAND families for one global predicate

The fixed-width construction specializes to the constant polynomial `1`.
Applying it to the upstream `FPPred.flag_mem_FP` verdict function produces one
NAND output deciding the same predicate at every input length. The extra seed
wire is arbitrary, and the polynomial gate bound includes length zero.

These are nonuniform existence results. They make no claim that a circuit
family is generated uniformly, or that a collection of length-specific tests
constitutes one global `FPPred` witness.
-/
namespace NuSeal.Exploration.FPNand
open Complexity

/-- Constant-width-one specialization on arbitrary input vectors. Output
projection changes no gates and avoids transports of the circuit output type. -/
theorem fp_first_bit_polynomial_nand_family_raw {f : List Bool → List Bool}
    (hf : f ∈ FP) :
    ∃ (q : Polynomial Nat) (A d : Nat)
      (family : (n : Nat) → NuSeal.NandArithmetic.Circuit (n+1) 1),
      (∀ n (input : Fin (n+1) → Bool),
        (family n).eval input 0 =
          (f (List.ofFn (fun i : Fin n => input i.castSucc)))[0]?.getD false) ∧
      (∀ n, (family n).gates ≤ q.eval n) ∧
      (∀ n, q.eval n ≤ A * (n+1)^d) := by
  obtain ⟨q, A, d, family, heval, hgates, hq⟩ :=
    fp_fixed_width_family hf (1 : Polynomial Nat)
  let first (n : Nat) : Fin ((1 : Polynomial Nat).eval n) := ⟨0, by simp⟩
  let family' (n : Nat) : NuSeal.NandArithmetic.Circuit (n+1) 1 :=
    (family n).mapOutput (fun _ => first n)
  refine ⟨q, A, d, family', ?_, ?_, hq⟩
  · intro n input
    simpa only [family', NuSeal.NandArithmetic.Circuit.eval_mapOutput,
      Function.comp_apply, first] using heval n input (first n)
  · intro n
    simpa only [family', NuSeal.NandArithmetic.Circuit.gates_mapOutput] using hgates n

/-- A constant-width-one family computes the first output bit of any FP
function, with `false` for an empty output and an explicit polynomial budget. -/
theorem fp_first_bit_polynomial_nand_family {f : List Bool → List Bool}
    (hf : f ∈ FP) :
    ∃ (q : Polynomial Nat) (A d : Nat)
      (family : (n : Nat) → NuSeal.NandArithmetic.Circuit (n+1) 1),
      (∀ (x : List Bool) (seed : Bool),
        (family x.length).eval (Fin.lastCases seed x.get) 0 =
          (f x)[0]?.getD false) ∧
      (∀ n, (family n).gates ≤ q.eval n) ∧
      (∀ n, q.eval n ≤ A * (n+1)^d) := by
  obtain ⟨q, A, d, family, heval, hgates, hq⟩ :=
    fp_first_bit_polynomial_nand_family_raw hf
  refine ⟨q, A, d, family, ?_, hgates, hq⟩
  intro x seed
  simpa only [Fin.lastCases_castSucc, List.ofFn_get] using
    heval x.length (Fin.lastCases seed x.get)

/-- First-bit specialization with a direct polynomial power gate bound. -/
theorem fp_first_bit_nand_family {f : List Bool → List Bool} (hf : f ∈ FP) :
    ∃ (A d : Nat)
      (family : (n : Nat) → NuSeal.NandArithmetic.Circuit (n+1) 1),
      (∀ (x : List Bool) (seed : Bool),
        (family x.length).eval (Fin.lastCases seed x.get) 0 =
          (f x)[0]?.getD false) ∧
      (∀ n, (family n).gates ≤ A * (n+1)^d) := by
  obtain ⟨q, A, d, family, heval, hgates, hq⟩ :=
    fp_first_bit_polynomial_nand_family hf
  exact ⟨A, d, family, heval, fun n => (hgates n).trans (hq n)⟩

/-- An FP Boolean flag has one exact NAND output at every length and seed. -/
theorem fp_flag_nand_family {flag : List Bool → Bool}
    (hf : (fun x => [flag x]) ∈ FP) :
    ∃ (A d : Nat)
      (family : (n : Nat) → NuSeal.NandArithmetic.Circuit (n+1) 1),
      (∀ (x : List Bool) (seed : Bool),
        (family x.length).eval (Fin.lastCases seed x.get) 0 = flag x) ∧
      (∀ n, (family n).gates ≤ A * (n+1)^d) := by
  simpa using fp_first_bit_nand_family hf

/-- The exact predicate endpoint on every input vector, for later circuit
composition without casts involving the length of `List.ofFn`. -/
theorem fpPred_single_output_nand_family_raw {R : List Bool → Prop} [DecidablePred R]
    (hR : FPPred R) :
    ∃ (A d : Nat)
      (family : (n : Nat) → NuSeal.NandArithmetic.Circuit (n+1) 1),
      (∀ n (input : Fin (n+1) → Bool),
        (family n).eval input 0 =
          decide (R (List.ofFn (fun i : Fin n => input i.castSucc)))) ∧
      (∀ n, (family n).gates ≤ A * (n+1)^d) := by
  obtain ⟨q, A, d, family, heval, hgates, hq⟩ :=
    fp_first_bit_polynomial_nand_family_raw hR.flag_mem_FP
  refine ⟨A, d, family, ?_, fun n => (hgates n).trans (hq n)⟩
  simpa using heval

/-- One global upstream polynomial-time predicate yields one nonuniform NAND
family with a single output, an explicit polynomial budget, and exact verdicts. -/
theorem fpPred_polynomial_nand_family {R : List Bool → Prop} [DecidablePred R]
    (hR : FPPred R) :
    ∃ (q : Polynomial Nat) (A d : Nat)
      (family : (n : Nat) → NuSeal.NandArithmetic.Circuit (n+1) 1),
      (∀ (x : List Bool) (seed : Bool),
        (family x.length).eval (Fin.lastCases seed x.get) 0 = decide (R x)) ∧
      (∀ n, (family n).gates ≤ q.eval n) ∧
      (∀ n, q.eval n ≤ A * (n+1)^d) := by
  simpa using fp_first_bit_polynomial_nand_family hR.flag_mem_FP

/-- Direct endpoint for compiling a single global incidence-query predicate:
all lengths and arbitrary seed inputs share one polynomial power gate bound. -/
theorem fpPred_single_output_nand_family {R : List Bool → Prop} [DecidablePred R]
    (hR : FPPred R) :
    ∃ (A d : Nat)
      (family : (n : Nat) → NuSeal.NandArithmetic.Circuit (n+1) 1),
      (∀ (x : List Bool) (seed : Bool),
        (family x.length).eval (Fin.lastCases seed x.get) 0 = decide (R x)) ∧
      (∀ n, (family n).gates ≤ A * (n+1)^d) :=
  fp_flag_nand_family hR.flag_mem_FP

end NuSeal.Exploration.FPNand
