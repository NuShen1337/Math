import Theoretical.Bounds.ColumnPlacement.CountPlaces
import Theoretical.Foundations.Tables.Amplification

/-! # Clearing the denominator of the capacity fraction -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem fill_fraction [Fintype V] (P : Table V d) (hd : 0 < d) (hb : 0 < b)
    (hk : 0 < k) {f : ℕ} (hf : 0 < f) :
    ((min (d*k*f) (b*(totalRank P*f)) : ℕ) : ℝ) / (d*k*f : ℕ) =
      min 1 (score P / ((k : ℝ)/b)) := by
  simp only [Nat.cast_min,Nat.cast_mul,score]
  rw [← min_div_div_right (by positivity),div_self (by positivity)]
  congr 1
  field_simp

theorem place_count [Fintype V] {P : Table V d} (hp : Fits F G r P) (k f : ℕ) :
    (∑ i, (amplify k (P i)).rank * f) = k*(totalRank P*f) := by
  simp only [amplify_rank k (hp.proj _),← sum_mul,totalRank]
  ring

end BoundaryDomains.Bounds.Capacity
