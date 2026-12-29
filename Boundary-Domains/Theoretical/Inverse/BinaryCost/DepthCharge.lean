import Theoretical.Inverse.BinaryCost.DivideBits
import Theoretical.Inverse.Shortening.ShortEquation

/-! # A quadratic gate bound in the spelled input rather than the expanded tree -/

noncomputable section
namespace BoundaryDomains.Short

open Finset
open scoped Classical

variable {I V : Type} [Fintype I] (S : I → Term V)

theorem depth_bits : depth (multiplicity S) ≤ digits S := by
  apply Nat.clog_le_of_le_pow
  have hh := sum_le_sum (s:=Finset.univ) (fun i _ => multiplicity_bound S i)
  rw [sum_const,smul_eq_mul,card_univ] at hh
  refine hh.trans ?_
  rw [digits,pow_add _ _ (Fintype.card I),mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=Fintype.card I)).le

theorem gate_bits [IndexOrder I] :
    (circuit S).rows.length ≤ spelling S + (spelling S)^2 ∧
    Fintype.card (circuit S).Aux ≤ spelling S + 2*(spelling S)^2 := by
  have hk : Fintype.card I ≤ digits S := by unfold digits; omega
  have he : 1 + ∑ i, (S i).2.length ≤ spelling S := by unfold spelling; omega
  have hs : digits S ≤ spelling S := by unfold spelling; omega
  have hd : depth (multiplicity S)*Fintype.card I ≤ (spelling S)^2 := by
    rw [sq]
    exact Nat.mul_le_mul ((depth_bits S).trans hs) (hk.trans hs)
  obtain ⟨hr,ha⟩ := equation_size S
  constructor <;> omega

end BoundaryDomains.Short
