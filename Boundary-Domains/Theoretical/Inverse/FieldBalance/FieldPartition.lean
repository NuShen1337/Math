import Theoretical.Inverse.FieldBalance.AssignRanks

/-! # Removing excess dimensions and filling deficits without extending the field -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem fill_field_axes {T : Table Axis (11*m)} (h : Clique T) (htf : ∀ i, Entries F (T i)) (hr : ∀ i, (T i).rank ≤ m) :
    ∃ S : Table Axis (11*m), Clique S ∧ (∀ i, Entries F (S i)) ∧ (∀ i, S i * T i = T i) ∧ ∀ i, (S i).rank = m := by
  let P := 1 - ∑ i, T i
  have hp : IsProjection P := (projection_one _).diff h.projection (Matrix.one_mul _)
  let f (i : Axis) := m - (T i).rank
  have hm : ∑ i, f i ≤ P.rank := by
    have he : P.rank + totalRank T = 11*m := by
      rw [← h.rank_total]
      exact (remove_rank (projection_one _) h.projection (Matrix.one_mul _)).trans
        (by rw [rank_one,Fintype.card_fin])
    have hs : (∑ i, f i) + totalRank T = 11*m := by
      have hv (i) : f i + (T i).rank = m := Nat.sub_add_cancel (hr i)
      rw [totalRank,← Finset.sum_add_distrib]
      simp only [hv,Finset.sum_const,Finset.card_univ,Axis,Fintype.card_fin,smul_eq_mul]
    omega
  have hpf : Entries F P := (Entries.one F).sub (Entries.sum _ (fun i _ => htf i))
  obtain ⟨U,hu,huf,hpU,hf⟩ := allocate_field_ranks f Finset.univ hp hpf hm
  have he (i j) : U i * T j = 0 := by
    have h0 : P * T j = 0 := by unfold P; rw [sub_mul,Matrix.one_mul,h.left,sub_self]
    calc
      _ = U i * (P * T j) := by rw [← Matrix.mul_assoc,hp.reverse (hu.proj i) (hpU i)]
      _ = 0 := by rw [h0,Matrix.mul_zero]
  have hv (i) := combine_rank (hu.proj i) (h.proj i) (he i i)
  refine ⟨fun i => U i + T i,⟨fun i => (hv i).1,?_⟩,fun i => (huf i).add (htf i),?_,?_⟩
  · intro i j hn
    rw [add_mul,mul_add,mul_add,hu.orth i j hn,he,h.orth i j hn,
      reverse_zero (hu.proj j) (h.proj i) (he j i),add_zero,add_zero]
  · intro i
    dsimp only
    rw [add_mul,he,zero_add,(h.proj i).idem]
  · intro i
    dsimp only
    rw [(hv i).2,hf i (Finset.mem_univ _)]
    exact Nat.sub_add_cancel (hr i)

theorem trim_field_axes {T : Table Axis d} (h : Clique T) (htf : ∀ i, Entries F (T i)) (m : ℕ) :
    ∃ A : Table Axis d, Clique A ∧ (∀ i, Entries F (A i)) ∧ (∀ i, T i * A i = A i) ∧
      ∀ i, (A i).rank = min m (T i).rank := by
  choose A ha hl hr haf using fun i => take_field_rank (h.proj i) (htf i) (min_le_right m (T i).rank)
  refine ⟨A,⟨ha,?_⟩,haf,hl,hr⟩
  intro i j hn
  calc
    _ = A i * (T i * T j) * A j := by
      rw [← Matrix.mul_assoc,(h.proj i).reverse (ha i) (hl i),Matrix.mul_assoc,hl]
    _ = 0 := by rw [h.orth i j hn,Matrix.mul_zero,Matrix.zero_mul]

end BoundaryDomains.Compiler
