import Theoretical.Bounds.FlagMotion.NestedVolumes

/-! # The moving flag contributes pairwise orthogonal lines -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d m n : ℕ} {M N Z : Square d}

theorem slice_project (hu : Zᴴ*Z = 1) (h : M*N = 1) (i : Fin d) :
    IsProjection (flagSlice N Z i) := by
  exact (prefix_project hu h i.isLt).diff (prefix_project hu h i.isLt.le)
    (prefix_contains hu h _ _ (Nat.le_succ _))

theorem slice_rank (hu : Zᴴ*Z = 1) (h : M*N = 1) (i : Fin d) :
    (flagSlice N Z i).rank = 1 := by
  have ht := (slice_project hu h i).trace_eq_rank
  rw [flagSlice,trace_sub,(prefix_project hu h i.isLt).trace_eq_rank,
    (prefix_project hu h i.isLt.le).trace_eq_rank,prefix_dimension hu h,
    prefix_dimension hu h] at ht
  have hx : (((flagSlice N Z i).rank : ℕ):ℂ) = 1 := by
    rw [flagSlice,← ht]
    change (((i.val+1 : ℕ):ℂ) - (i.val:ℂ)) = 1
    push_cast
    ring
  exact_mod_cast hx

theorem slice_zero (hu : Zᴴ*Z = 1) (h : M*N = 1) {i j : Fin d} (hij : i < j) :
    flagSlice N Z j * flagSlice N Z i = 0 := by
  have hp : i.val + 1 ≤ j.val := hij
  rw [flagSlice,flagSlice,sub_mul,mul_sub,mul_sub,
    prefix_contains hu h _ _ (hp.trans (Nat.le_succ _)),
    prefix_contains hu h _ _ ((Nat.le_succ _).trans (hp.trans (Nat.le_succ _))),
    prefix_contains hu h _ _ hp,prefix_contains hu h _ _ ((Nat.le_succ _).trans hp),sub_self]

theorem slice_pair (hu : Zᴴ*Z = 1) (h : M*N = 1) (i j : Fin d) :
    pair (flagSlice N Z i) (flagSlice N Z j) = if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with hlt|rfl|hlt
  · rw [ite_eq_right hlt.ne,pair_comm,pair,(slice_project hu h _).hermitian,slice_zero hu h hlt]
    simp
  · rw [ite_eq_left rfl,← energy,projection_energy (slice_project hu h _),slice_rank hu h]
    simp
  · rw [ite_eq_right hlt.ne',pair,(slice_project hu h _).hermitian,slice_zero hu h hlt]
    simp

end BoundaryDomains.Bounds.Flow
