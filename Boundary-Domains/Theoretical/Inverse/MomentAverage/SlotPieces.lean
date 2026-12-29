import Theoretical.Inverse.MomentAverage.GridChain

/-! # Orthogonal equal-trace pieces with sum one -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B P Q X Y V W : R} {m n : ℕ}

theorem TraceGrid.proj (D : TraceGrid τ n) (i : Fin n) : IsStarProjection (D.piece i) :=
  ((D.projection _ i.isLt.le).le_iff_sub (D.projection _ i.isLt)).mp
    (D.sorted _ _ (Nat.le_succ _) i.isLt)

omit [StarOrderedRing R] in
theorem TraceGrid.mass (D : TraceGrid τ n) (F : FiniteFactor τ) (i : Fin n) :
    (τ (D.piece i)).re = 1/(n:ℝ) := by
  rw [piece,F.trace_sub,Complex.sub_re,D.size _ i.isLt,D.size _ i.isLt.le,Nat.cast_succ]
  ring

theorem TraceGrid.kills (D : TraceGrid τ n) (i j : Fin n) (h : i < j) :
    D.piece i * D.piece j = 0 := by
  have hab : D.piece i ≤ D.level j.val :=
    (sub_le_self _ (D.projection _ i.isLt.le).nonneg).trans
      (D.sorted _ _ (Fin.lt_def.mp h) j.isLt.le)
  have hac := hab.trans (D.sorted _ _ (Nat.le_succ _) j.isLt)
  conv_lhs => rhs; rw [piece]
  rw [mul_sub,((D.proj i).le_iff_mul_eq_left (D.projection _ j.isLt)).mp hac,
    ((D.proj i).le_iff_mul_eq_left (D.projection _ j.isLt.le)).mp hab,sub_self]

theorem TraceGrid.ortho (D : TraceGrid τ n) (i j : Fin n) (h : i ≠ j) :
    D.piece i * D.piece j = 0 := by
  rcases lt_or_gt_of_ne h with hl|hl
  · exact D.kills i j hl
  simpa only [star_mul,(D.proj i).isSelfAdjoint.star_eq,(D.proj j).isSelfAdjoint.star_eq,
    star_zero] using congrArg star (D.kills _ _ hl)

omit [StarOrderedRing R] in
theorem TraceGrid.total (D : TraceGrid τ n) : ∑ i, D.piece i = 1 := by
  have h := Fin.sum_univ_eq_sum_range (fun i => D.level (i+1) - D.level i) n
  simpa only [piece,sum_range_sub,D.first,D.last,sub_zero] using h

end BoundaryDomains.Tracial
