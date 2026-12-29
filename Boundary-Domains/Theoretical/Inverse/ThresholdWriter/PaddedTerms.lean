import Statement.Inverse.ThresholdWriter.SafeEquation
import Theoretical.Inverse.Shortening.ShortList

/-! # A fixed leading term bounds the final amplification -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

open Short

theorem reserve_value (X : Table V d) (f : Expr V) :
    eval X (reserve f) = eval X f := by
  simp [reserve,eval]

theorem reserve_multiplicity (f : Expr V) :
    2 * denom (terms (reserve f)) ≤ 2^depth (multiplicity (terms (reserve f))) := by
  let S := terms (reserve f)
  let i : Fin (expand (reserve f)).length := ⟨0,by simp [reserve,expand]⟩
  have hi : (S i).1 = 2 := by rfl
  have hm : multiplicity S i = 2 * denom S := by
    rw [Short.multiplicity,integer,hi]
    norm_num [Int.natAbs_mul,Nat.mul_comm]
  apply le_trans _ (Nat.le_pow_clog (by decide : 1 < 2) (∑ j, multiplicity S j))
  exact hm.symm.le.trans (single_le_sum (f:=multiplicity S) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem reserve_bound (f : Expr V) : buildPrice (terms (reserve f)) ≤ 1 := by
  rw [buildPrice,scale,← mul_div_assoc,div_le_one (by positivity)]
  exact_mod_cast reserve_multiplicity f

end BoundaryDomains.Minimum
