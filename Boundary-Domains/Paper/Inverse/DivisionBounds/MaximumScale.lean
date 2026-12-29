import Paper.Inverse.DivisionBounds.HalfScale

/-! # The exact half-maximum constant, including the empty program -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {V W J : Type*} {d m : ℕ} {F : Coeff} {t : ℝ}
    {X : Table V d} {A : Table (V ⊕ Bool) d}
variable [Fintype V] [DecidableEq V]
variable [Fintype J]

theorem divided_price_at {C : ℝ} (F : Coeff) (L : J → Expr V) (d : ℕ)
    (hm : 0 < m) (ht : 0 ≤ t) (hC : ∀ j, coverScale m (L j) ≤ 2*C) :
    price F L d (C*t) ≤ m*price F (divide L m) d t := by
  obtain ⟨A,ha,hx⟩ := price_attained F (divide L m) d t
  rw [← hx,← mul_div_assoc,← Nat.cast_mul]
  refine (price_le _ _ ha.restrict).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
  rw [divided_cost,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (half_scale_charge (L j) m ha ht (hC j)).trans ?_
  rw [Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add ((Nat.add_comm _ _).le.trans
    (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hm) _)) (Nat.le_mul_of_pos_left _ hm)

theorem maximum_scale (L : J → Expr V) (hm : 0 < m) :
    ∃ C : ℝ, IsGreatest (insert 1 (Set.range (fun j => coverScale m (L j)/2))) C ∧
      (IsEmpty J → C = 1) ∧
      ∀ F d t, 0 ≤ t → price F L d (C*t) ≤ m*price F (divide L m) d t := by
  let S := insert (1:ℝ) (Set.range (fun j => coverScale m (L j)/2))
  have hS : S.Finite := (Set.finite_range _).insert _
  obtain ⟨C,hmem,hh⟩ := Finset.exists_max_image hS.toFinset id
    ⟨1,hS.mem_toFinset.mpr (.inl rfl)⟩
  have hC : IsGreatest S C := ⟨hS.mem_toFinset.mp hmem,
    fun y hy => hh y (hS.mem_toFinset.mpr hy)⟩
  refine ⟨C,hC,?_,fun F d t ht => divided_price_at F L d hm ht ?_⟩
  · intro he
    rcases hC.1 with h|⟨j,_⟩
    · exact h
    exact isEmptyElim j
  intro j
  have h := hC.2 (show coverScale m (L j)/2 ∈ S from .inr ⟨j,rfl⟩)
  linarith

end BoundaryDomains.Program
