import Statement.Inverse.Counter.PacketData
import Theoretical.Inverse.Dimension.RankCalculus

/-! # Scalar arithmetic and removal of nonzero scalar factors -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

omit [StarRing R] in
theorem scalar_one : scalar (R:=R) 1=1 := by rw [scalar,Rat.cast_one,map_one]

omit [StarRing R] in
theorem scalar_zero : scalar (R:=R) 0=0 := by rw [scalar,Rat.cast_zero,map_zero]

omit [StarRing R] in
theorem scalar_sub (p q : ℚ) : scalar (R:=R) (p-q)=scalar p-scalar q := by
  rw [scalar,Rat.cast_sub,map_sub]
  rfl

omit [StarRing R] in
theorem scalar_mul (p q : ℚ) : scalar (R:=R) (p*q)=scalar p*scalar q := by
  rw [scalar,Rat.cast_mul,map_mul]
  rfl

omit [StarRing R] in
theorem scalar_smul (q : ℚ) (A : R) : scalar q*A=(q:ℂ) • A := by
  rw [scalar,Algebra.smul_def]

theorem drop_scalar {q : ℚ} (hq : q ≠ 0) (h : D.rk (X*scalar q) ≤ x) : D.rk X ≤ x := by
  have he := (D.rank_right (X*scalar q) (scalar q⁻¹)).trans h
  rwa [mul_assoc,← scalar_mul,mul_inv_cancel₀ hq,scalar_one,mul_one] at he

omit [Algebra ℂ R] in
theorem keep_left (h : D.Close x X Y) (h' : D.rk X ≤ y) : D.rk Y ≤ y+x :=
  (D.rank_diff _ _).trans (add_le_add h' h.symm)

end BoundaryDomains.Controller
