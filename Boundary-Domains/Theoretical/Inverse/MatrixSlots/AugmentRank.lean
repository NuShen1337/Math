import Theoretical.Inverse.Balance.Trim
import Theoretical.Foundations.Corners.ResidualVertex

/-! # Enlarging a projection without moving its original range -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem enlarge {P : Square d} (hp : IsProjection P) (hr : P.rank ≤ m) (hm : m ≤ d) :
    ∃ Q : Square d, IsProjection Q ∧ Q*P=P ∧ Q.rank=m := by
  have ht := Residual.complement_rank hp
  obtain ⟨R,hr',ha,hb⟩ := Compiler.take_rank (Residual.complement hp) (show d-m ≤ (1-P).rank by omega)
  have hv := (Residual.complement hp).reverse hr' ha
  rw [mul_sub,mul_one] at hv
  have hz : R*P=0 := (sub_eq_self.mp hv)
  have h := Residual.complement_rank hr'
  exact ⟨_,Residual.complement hr',by rw [sub_mul,one_mul,hz,sub_zero],by omega⟩

end BoundaryDomains.RankRing
