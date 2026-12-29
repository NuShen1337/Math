import Statement.Inverse.Comparison.SupportCutData
import Theoretical.Inverse.RankIdeal.RankRepetition

/-! # Counts on coordinate projections and on repeated source projections -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable [Ring R] [StarRing R] {D : Tower} [Fintype I]

theorem proj_one (R I : Type) [Ring R] [StarRing R] [Fintype I] [DecidableEq I] :
    Proj (1 : Matrix I I R) := by
  exact ⟨conjTranspose_one,one_mul _⟩

theorem proj_copies {P : Matrix I I R} (hp : Proj P) (k : ℕ) :
    Proj (copies k P) := by
  constructor
  · ext i j
    simp only [copies,conjTranspose_apply,blockDiagonal_apply]
    by_cases h : i.2=j.2
    · simp only [h,↓reduceIte]
      exact congrArg (fun X => X i.1 j.1) hp.1
    · simp [h,Ne.symm h]
  · rw [copies,← blockDiagonal_mul]
    simp only [hp.2]

omit [StarRing R] in
theorem mtrace_copies (τ : R → ℂ) (P : Matrix I I R) (k : ℕ) :
    mtrace τ (copies k P) = (k:ℝ)*mtrace τ P := by
  simp [mtrace,copies,blockDiagonal_apply,Fintype.sum_prod_type,mul_sum]

theorem mtrace_one [Algebra ℂ R] {τ : R → ℂ} (ht : Tracial.FiniteFactor τ) (I : Type)
    [Fintype I] [DecidableEq I] : mtrace τ (1 : Matrix I I R) = Fintype.card I := by
  have h := ht.normalized 1
  rw [map_one] at h
  simp [mtrace,h]

omit [StarRing R] in
theorem rk_map_one (φ : R →+* D.Space) (I : Type) [Fintype I] [DecidableEq I] :
    D.rk ((1 : Matrix I I R).map φ) = Fintype.card I := by
  rw [Matrix.map_one _ (map_zero φ) (map_one φ),rk_one]

omit [StarRing R] in
theorem rk_map_copies (φ : R →+* D.Space) (P : Matrix I I R) (k : ℕ) :
    D.rk ((copies k P).map φ) = (k:ℝ) * D.rk (P.map φ) := by
  rw [copies,blockDiagonal_map _ _ (map_zero φ)]
  exact rk_copies k _

end BoundaryDomains.RankRing
