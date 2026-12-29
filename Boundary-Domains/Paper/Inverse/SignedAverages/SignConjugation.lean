import Paper.Inverse.SignedAverages.PermutationTrace
import Paper.Inverse.TraceAlgebra.Signs

/-! # The full signed-permutation average has scalar image -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology Matrix Program Finset Unitary
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

theorem signed_conjugation [NeZero d] (A : Square d) :
    let I := Equiv.Perm (Fin d) × (Fin d → Bool)
    ∃ U : I → unitary (Square d),
      (∀ p, (U p).val = signMatrix p.2 *
        (1 : Square d).submatrix p.1 (Equiv.refl _)) ∧
      ∑ p, (U p).val * A * star (U p).val =
        ((Fintype.card I:ℂ)*mean A) • (1 : Square d) := by
  let P (e : Equiv.Perm (Fin d)) := (1 : Square d).submatrix e (Equiv.refl _)
  have he (e : Equiv.Perm (Fin d)) : star (P e) =
      (1 : Square d).submatrix (Equiv.refl _) e := by
    simp only [P,star_eq_conjTranspose,conjTranspose_submatrix,conjTranspose_one]
  have hp (e : Equiv.Perm (Fin d)) : P e ∈ unitary (Square d) := by
    rw [Unitary.mem_iff,he]
    simp only [P,submatrix_mul_equiv,Matrix.one_mul,submatrix_one_equiv,and_self]
  let U (p : Equiv.Perm (Fin d) × (Fin d → Bool)) : unitary (Square d) :=
    ⟨signMatrix p.2,sign_unitary _⟩ * ⟨P p.1,hp _⟩
  have hu (e : Equiv.Perm (Fin d)) (s : Fin d → Bool) :
      (U (e,s)).val * A * star (U (e,s)).val =
        signMatrix s * A.submatrix e e * star (signMatrix s) := by
    change signMatrix s * P e * A * star (signMatrix s * P e) = _
    have hj : A.submatrix e e = P e * A * star (P e) := by
      rw [he,show P e = (1 : Square d).submatrix e (Equiv.refl _) from rfl,
        one_submatrix_mul,mul_submatrix_one]
      simp
    rw [hj,star_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨U,fun p => rfl,?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [hu,sign_average]
  ext i j
  rw [Matrix.sum_apply,Matrix.smul_apply]
  by_cases h : i = j
  · subst j
    simp only [diagonal_apply_eq,submatrix_apply,nsmul_eq_mul,← Finset.mul_sum,perm_entry_sum,
      Matrix.one_apply_eq,smul_eq_mul,mul_one,Fintype.card_prod,Nat.cast_mul]
    ring
  simp only [diagonal_apply_ne _ h,sum_const_zero,Matrix.one_apply_ne h,smul_zero]

end BoundaryDomains.Tracial
