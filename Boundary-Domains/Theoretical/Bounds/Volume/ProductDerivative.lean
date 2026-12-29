import Theoretical.Bounds.Flow.TraceCalculus

/-! # First-order terms in the Leibniz determinant at the identity -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Equiv

variable {A : ℝ → Square d} {H : Square d} {t : ℝ}

theorem entry_deriv (h : HasDerivAt A H t) (i j : Fin d) :
    HasDerivAt (fun s => A s i j) (H i j) t := by
  let L : Square d →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t h

theorem displaced {σ : Perm (Fin d)} (hs : σ ≠ 1) (i : Fin d) :
    ∃ j : Fin d, j ≠ i ∧ σ j ≠ j := by
  by_contra! he
  apply hs
  ext j : 1
  by_cases hj : j = i
  · subst j
    by_contra hn
    exact hn (σ.injective (he (σ i) hn))
  exact he j hj

theorem other_factor {σ : Perm (Fin d)} (hs : σ ≠ 1) (i : Fin d) :
    ∏ j ∈ univ.erase i, (1 : Square d) (σ j) j = 0 := by
  obtain ⟨j,hj,hσ⟩ := displaced hs i
  exact prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ _⟩) (Matrix.one_apply_ne hσ)

theorem perm_deriv (h : HasDerivAt A H t) (he : A t = 1) (σ : Perm (Fin d)) :
    HasDerivAt (fun s => ((Perm.sign σ : ℤ) : ℂ) * ∏ i, A s (σ i) i)
      (if σ = 1 then H.trace else 0) t := by
  have hd := HasDerivAt.fun_finsetProd (u := univ) (f := fun i s => A s (σ i) i)
    (f' := fun i => H (σ i) i) (fun i _ => entry_deriv h (σ i) i)
  have hh := hd.const_mul ((Perm.sign σ : ℤ) : ℂ)
  rw [he] at hh
  by_cases hs : σ = 1
  · subst σ
    have hd (i : Fin d) : ∏ j ∈ univ.erase i, (1 : Square d) ((1 : Perm (Fin d)) j) j = 1 :=
      prod_eq_one fun j _ => Matrix.one_apply_eq j
    simp only [hd] at hh
    simpa [Matrix.trace] using hh
  simpa [hs,other_factor hs] using hh

end BoundaryDomains.Bounds.Flow
