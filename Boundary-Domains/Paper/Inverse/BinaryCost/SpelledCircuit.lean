import Theoretical.Inverse.BinaryCost.DepthCharge
import Paper.Inverse.Shortening.Shortening

/-! # A single quadratic upper bound for every explicitly expanded input list -/

noncomputable section
namespace BoundaryDomains.Short

open Program Finset
open scoped Classical

variable {V J : Type} [Fintype J] (L : J → Expr V)

theorem explicit_size :
    let n := ∑ j, spelling (terms (L j))
    (rows L).length ≤ 1 + n + n^2 := by
  let n := ∑ j, spelling (terms (L j))
  rw [rows]
  split
  · exact (Nat.le_add_right 1 _).trans (Nat.le_add_right _ _)
  · rw [bundle_length]
    have hh (j : J) : spelling (terms (L j)) ≤ n :=
      single_le_sum (f:=fun i => spelling (terms (L i))) (fun _ _ => Nat.zero_le _) (mem_univ j)
    calc
      _ ≤ ∑ j, (spelling (terms (L j)) + spelling (terms (L j))*n) := by
        refine sum_le_sum fun j _ => (gate_bits (terms (L j))).1.trans ?_
        rw [sq]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hh j)) _
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_mul]
        change n+n*n ≤ 1+n+n^2
        rw [sq]
        omega

end BoundaryDomains.Short
