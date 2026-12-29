import Paper.Inverse.TraceAlgebra.MeanTrace

/-! # Averaging each diagonal entry over all permutations -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology Matrix Program Finset Unitary
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

theorem perm_entry_sum [NeZero d] (A : Square d) (i : Fin d) :
    ∑ e : Equiv.Perm (Fin d), A (e i) (e i) =
      (Fintype.card (Equiv.Perm (Fin d)):ℂ)*mean A := by
  let u (j : Fin d) := ∑ e : Equiv.Perm (Fin d), A (e j) (e j)
  have he (j : Fin d) : u i = u j := by
    let f (e : Equiv.Perm (Fin d)) := A (e i) (e i)
    let g : Equiv.Perm (Equiv.Perm (Fin d)) := Equiv.mulRight (Equiv.swap i j)
    have hh (e : Equiv.Perm (Fin d)) : f (g e) = A (e j) (e j) := by
      change A (e (Equiv.swap i j i)) (e (Equiv.swap i j i)) = _
      rw [Equiv.swap_apply_left]
    simpa only [hh] using (Equiv.sum_comp g f).symm
  have hh : (d:ℂ)*u i = (Fintype.card (Equiv.Perm (Fin d)):ℂ)*A.trace := by
    calc
      _ = ∑ _ : Fin d, u i := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ = ∑ j, u j := sum_congr rfl fun j _ => he j
      _ = _ := by
        unfold u
        rw [sum_comm]
        have ht (e : Equiv.Perm (Fin d)) : ∑ j, A (e j) (e j) = A.trace :=
          Equiv.sum_comp e (fun j => A j j)
        simp_rw [ht]
        rw [sum_const,card_univ,nsmul_eq_mul]
  change u i = _
  rw [mean,← mul_div_assoc,eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne d)),mul_comm]
  exact hh

end BoundaryDomains.Tracial
