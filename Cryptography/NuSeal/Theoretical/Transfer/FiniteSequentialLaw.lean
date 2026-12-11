import Theoretical.Transfer.CryptographicKernels
import MathlibImports

/-!
# Exact law of ordered coordinate sampling

Reconstructed after restoration of v7. This is a semantic bridge for a
physically unrolled controller, not an implementation of arbitrary real kernels.
All coordinate laws are fixed only after the shared context is fixed.
-/
namespace NuSeal.FiniteRealLaw
open scoped BigOperators
variable {A : Type*} [Fintype A]

noncomputable def ordered : {n : Nat} → (Fin n → FiniteRealLaw A) →
    FiniteRealLaw (Fin n → A)
  | 0, _ => pure Fin.elim0
  | n + 1, K => (K 0).bind fun a =>
      (ordered (fun i : Fin n => K i.succ)).map
        (fun xs : Fin n → A => Fin.cons (α := fun _ : Fin (n+1) => A) a xs)

theorem independent_cons {n : Nat} (K : Fin (n+1) → FiniteRealLaw A) :
    independent K = (K 0).bind fun a =>
      (independent (fun i : Fin n => K i.succ)).map
        (fun xs : Fin n → A => Fin.cons (α := fun _ : Fin (n+1) => A) a xs) := by
  apply eq_of_expect_eq
  intro test
  rw [expect_bind]
  simp only [expect_map]
  simp only [expect, independent, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)).symm
  intro x
  simp only [Fin.consEquiv, Equiv.coe_fn_symm_mk,
    Fin.prod_univ_succ, Fin.tail_def]
  have hcons : Fin.cons (α := fun _ : Fin (n+1) => A) (x 0) (fun i => x i.succ) = x :=
    Fin.cons_self_tail x
  rw [hcons]
  ring

/-- Full product-law equality, retaining all failure and zero-weight outcomes. -/
theorem ordered_eq_independent {n : Nat} (K : Fin n → FiniteRealLaw A) :
    ordered K = independent K := by
  induction n with
  | zero =>
    apply eq_of_weight_eq
    funext x
    have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [ordered, pure, independent, hx]
  | succ n ih =>
    rw [independent_cons]
    simp only [ordered, ih]

/-- Exactly uniform tape from sequential fair bits, including the empty tape. -/
theorem ordered_fair_bits (n : Nat) :
    ordered (fun _ : Fin n => uniform Bool) = uniform (Fin n → Bool) := by
  rw [ordered_eq_independent, uniform_pi]

theorem ordered_bind_eq_independent {n : Nat} {B : Type*} [Fintype B]
    (K : Fin n → FiniteRealLaw A) (post : (Fin n → A) → FiniteRealLaw B) :
    (ordered K).bind post = (independent K).bind post := by
  rw [ordered_eq_independent]

end NuSeal.FiniteRealLaw
