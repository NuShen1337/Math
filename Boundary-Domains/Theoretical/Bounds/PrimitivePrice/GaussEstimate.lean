import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.ContentIdeal
import Theoretical.Bounds.Heights.HeightEmbeddings

/-! # A primitive integral polynomial has unit Gauss norm at each finite place -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Real NumberField Height Module Finset
open scoped NumberField Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
open Polynomial
variable {p : ℤ[X]} {ι : Type}

theorem nonarch_place (v : FinitePlace K) : IsNonarchimedean v.val :=
  v.add_le

theorem integer_estimate (v : FinitePlace K) (a : ℤ) : v.val (a : K) ≤ 1 := by
  exact IsNonarchimedean.apply_intCast_le_one (by simp) (map_one _) (fun x => by simp)
    (nonarch_place v)

theorem primitive_gauss (v : FinitePlace K) (hp : p.IsPrimitive) :
    (p.map (Int.castRingHom K)).gaussNorm v.val 1 = 1 := by
  let f := p.map (Int.castRingHom K)
  let M := f.gaussNorm v.val 1
  have h (i : ℕ) : f.coeff i = (p.coeff i : K) := by simp [f]
  refine le_antisymm ?_ ?_
  · obtain ⟨i,hi⟩ := f.exists_eq_gaussNorm v.val 1
    change M ≤ 1
    unfold M
    rw [hi,h,one_pow,mul_one]
    exact integer_estimate v _
  have hm : (1:ℤ) ∈ Ideal.span (p.coeffs : Set ℤ) := by
    rw [← contentIdeal_def,(isPrimitive_iff_contentIdeal_eq_top p).mp hp]
    exact Submodule.mem_top
  have hM : 0 ≤ M := gaussNorm_nonneg _ _ zero_le_one
  have hj : v.val ((1:ℤ) : K) ≤ M := by
    refine Submodule.span_induction (R:=ℤ) (M:=ℤ) (s:=(p.coeffs : Set ℤ)) (x:=1)
      (p:=fun a _ => v.val (a : K) ≤ M) ?_ ?_ ?_ ?_ hm
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp ha
      simpa only [h,one_pow,mul_one] using f.le_gaussNorm v.val zero_le_one i
    · simpa using hM
    · intro a b _ _ ha hb
      rw [Int.cast_add]
      exact (nonarch_place v _ _).trans (max_le ha hb)
    · intro a b _ hb
      rw [smul_eq_mul,Int.cast_mul,map_mul]
      exact (mul_le_of_le_one_left (v.val.nonneg _) (integer_estimate v a)).trans hb
  simpa using hj

end BoundaryDomains.Bounds.LogPotential
