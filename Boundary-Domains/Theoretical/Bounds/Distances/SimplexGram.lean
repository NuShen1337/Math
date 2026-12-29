import Statement.Bounds.Sparse.SimplexData
import Theoretical.Bounds.Distances.Metric

/-! # Exact inner products in the private coordinate spaces -/

noncomputable section
namespace BoundaryDomains.Bounds.Simplex

open Matrix Finset
open scoped Classical

variable {p d m n : ℕ} {γ Φ ε : ℝ} {V : Type}

theorem coord_center (j : Fin p) : ∑ i, coord i j = 0 := by
  have h : (p:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos j))
  simp [coord,← Finset.mul_sum,Finset.sum_sub_distrib,h]

theorem coord_gram (hp : 1 < p) (i j : Fin p) :
    (∑ l, coord i l * coord j l) =
      if i=j then 1/2 else -(1/(2*((p:ℝ)-1))) := by
  have h : (1:ℝ) < p := by exact_mod_cast hp
  let c := Real.sqrt (p / (2*((p:ℝ)-1)))
  have he : c^2 = p / (2*((p:ℝ)-1)) :=
    Real.sq_sqrt (div_nonneg (by positivity) (by linarith))
  have hc : ∑ l, coord j l = 0 := by
    simpa only [coord,eq_comm] using coord_center j
  have ht (l : Fin p) : coord i l * coord j l =
      c * ((if l=i then coord j l else 0) - (p:ℝ)⁻¹ * coord j l) := by
    change c * ((if l=i then 1 else 0) - (p:ℝ)⁻¹) * coord j l = _
    split <;> ring
  simp_rw [ht]
  rw [← mul_sum,sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ _),← mul_sum,hc,
    mul_zero,sub_zero]
  change c * (c * ((if i=j then 1 else 0) - (p:ℝ)⁻¹)) = _
  rw [← mul_assoc,← sq,he]
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  have h₂ : (p:ℝ) ≠ 0 := by linarith
  split <;> field_simp
  ring

theorem centered (e : Space d p V ≃ Fin n) (a : V × Bool) :
    ∑ i, offset e a i = 0 := by
  ext x j
  rw [Matrix.sum_apply]
  obtain ⟨x,rfl⟩ := e.surjective x
  rcases x with x|⟨b,k⟩
  · simp [offset]
  · by_cases h : b=a <;> simp [offset,h,coord_center]

variable [Fintype V]

theorem pair_coordinates (e : Space d p V ≃ Fin n) (X Y : Block ℝ n 1) :
    pair X Y = ∑ x, X (e x) 0 * Y (e x) 0 := by
  rw [Equiv.sum_comp e (fun x => X x 0 * Y x 0)]
  simp [pair,trace,mul_apply]

theorem base_gram (e : Space d p V ≃ Fin n) (u v : Block ℝ d 1) :
    pair (base e u) (base e v) = pair u v := by
  rw [pair_coordinates e]
  simp [Fintype.sum_sum_type,base,pair,trace,mul_apply]

theorem base_orthogonal (e : Space d p V ≃ Fin n) (u : Block ℝ d 1)
    (a : V × Bool) (i : Fin p) :
    pair (base e u) (offset e a i) = 0 := by
  rw [pair_coordinates e]
  simp [Fintype.sum_sum_type,base,offset]

theorem offset_gram (hp : 1 < p) (e : Space d p V ≃ Fin n)
    (a b : V × Bool) (i j : Fin p) :
    pair (offset e a i) (offset e b j) =
      if a=b then (if i=j then 1/2 else -(1/(2*((p:ℝ)-1)))) else 0 := by
  rw [pair_coordinates e,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [offset,of_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,
    zero_mul,sum_const_zero,zero_add]
  rw [sum_eq_single a]
  · by_cases h : a=b
    · simp [h,coord_gram hp]
    · simp [h]
  · intro c _ h
    simp [h]
  · simp

end BoundaryDomains.Bounds.Simplex
