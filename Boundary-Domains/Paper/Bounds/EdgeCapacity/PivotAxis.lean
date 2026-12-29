import Paper.Bounds.EdgeCapacity.AxisBasis

/-! # The left column gives equal weight to every output axis -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {J L : Type} [Fintype J] {S : ProductList L J} {d s r : ℕ} {F : Coeff}
  {P : Table (Stage J) d} {T : Table (Check S) d} {U : Table (Port (Option J) L) d}
  {B : Block ℂ d s}

theorem left_contribution (h : Display (layout S) F s P T U)
    (hf : T (.inr false)*B = B) (j : J) :
    Bᴴ * (P (some (some j)) * B) = Bᴴ * (P (some (some S.pivot)) * B) := by
  by_cases hj : j = S.pivot
  · rw [hj]
  have hne : some S.pivot ≠ some j := fun e => hj (Option.some.inj e.symm)
  let a : Port (Option J) L := (arc hne,S.id)
  have hm : (layout S).requirePort a (!(S.sign j)) (.inr false) :=
    Or.inl ⟨rfl, by simp [a,arc,rules,branches,hj]⟩
  have ho := h.axes.orth (some (some S.pivot)) (some (some j))
    (fun e => hne (Option.some.inj e))
  apply equal_contribution (h.axes.proj _) ho (h.arrows a) (!(S.sign j))
  have he := congrArg (fun M : Square d => M*B) (h.port a _ _ hm)
  simp only [Matrix.mul_assoc,hf,Matrix.zero_mul] at he
  exact he

theorem pivot_gram (h : Display (layout S) F s P T U)
    (hf : T (.inr false)*B = B) (hb : Bᴴ*B = 1) :
    (Fintype.card J:ℂ) • (Bᴴ * (P (some (some S.pivot))*B)) = 1 := by
  have hz (i : Stage J) (he : P i * T (.inr false) = 0) : Bᴴ * (P i * B) = 0 := by
    have ht : P i * B = 0 := by
      calc
        _ = P i * (T (.inr false) * B) := by rw [hf]
        _ = 0 := by rw [← Matrix.mul_assoc,he,Matrix.zero_mul]
    rw [ht,Matrix.mul_zero]
  have h₁ := hz none (zero_rev (h.proj _) (h.axes.proj _) (h.spare _))
  have h₂ := hz (some none) (h.support none (.inr false) ⟨by simp [rules,origin],rfl⟩)
  have hu : (∑ i, Bᴴ * (P i * B)) = 1 := by
    rw [← Matrix.mul_sum,← Matrix.sum_mul,h.full,Matrix.one_mul,hb]
  rw [Fintype.sum_option,h₁,Fintype.sum_option,h₂] at hu
  simpa only [left_contribution h hf,sum_const,card_univ,zero_add,add_zero,Nat.cast_smul_eq_nsmul]
    using hu

theorem pivot_basis (h : Display (layout S) F s P T U)
    (hs : Fintype.card J = r^2) (hc : coordinate (T (.inr false))) :
    ∃ A : Block ℂ d s, Entries F A ∧ Aᴴ*A = 1 ∧ plane A = P (some (some S.pivot)) := by
  obtain ⟨B,fb,hb,hp⟩ := mask_basis F hc (h.height _)
  have hf : T (.inr false)*B = B := by rw [← hp,plane_fixed hb]
  have he := pivot_gram h hf hb
  rw [hs,Nat.cast_pow] at he
  exact scaled_axis_basis (h.axes.proj _) (h.size _) (h.field _) fb he

end BoundaryDomains.Bounds.Capacity
