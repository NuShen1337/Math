import Paper.Inverse.TraceAlgebra.TraceClass
import Theoretical.Inverse.Spectra.OrderedPair

/-! # Cancellation by signed permutations -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology Matrix Program
open scoped Matrix.Norms.L2Operator
variable {V J : Type*} {ω : Filter ℕ}

open Unitary
variable {d : ℕ}

def signAt (s : Fin d → Bool) (i : Fin d) : ℂ := if s i then -1 else 1

def signMatrix (s : Fin d → Bool) : Square d := diagonal (signAt s)

theorem sign_star (s : Fin d → Bool) : star (signMatrix s) = signMatrix s := by
  rw [signMatrix,star_eq_conjTranspose,diagonal_conjTranspose]
  congr 1
  funext i
  cases h : s i <;> simp [signAt,h]

theorem sign_unitary (s : Fin d → Bool) : signMatrix s ∈ unitary (Square d) := by
  rw [Unitary.mem_iff,sign_star,and_self,signMatrix,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext i
  cases h : s i <;> simp [signAt,h]

theorem signs_cancel (A : Square d) {i j : Fin d} (h : j ≠ i) :
    ∑ s : Fin d → Bool, signAt s i * A i j * signAt s j = 0 := by
  let flip : Equiv.Perm (Fin d → Bool) := Equiv.piCongrRight
    (fun k => if k=i then Equiv.swap false true else Equiv.refl _)
  let f (s : Fin d → Bool) := signAt s i * A i j * signAt s j
  have hf (s : Fin d → Bool) : f (flip s) = - f s := by
    have he : signAt (flip s) i = -signAt s i := by
      cases hsi : s i <;> simp [flip,signAt,hsi]
    have hh : signAt (flip s) j = signAt s j := by simp [flip,signAt,h]
    simp [f,he,hh]
  have hz := Equiv.sum_comp flip f
  simp_rw [hf,Finset.sum_neg_distrib] at hz
  exact neg_eq_self.mp hz

theorem sign_average (A : Square d) :
    ∑ s : Fin d → Bool, signMatrix s * A * star (signMatrix s) =
      diagonal (fun i => Fintype.card (Fin d → Bool) • A i i) := by
  ext i j
  simp only [sign_star]
  simp only [signMatrix,Matrix.sum_apply,mul_diagonal,diagonal_mul]
  by_cases h : j = i
  · subst j
    have he (s : Fin d → Bool) : signAt s i * A i i * signAt s i = A i i := by
      unfold signAt
      split <;> ring
    simp only [he,Finset.sum_const,Finset.card_univ,diagonal_apply_eq]
  · rw [signs_cancel _ h,diagonal_apply_ne _ (Ne.symm h)]

end BoundaryDomains.Tracial
