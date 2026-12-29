import Theoretical.Bounds.Petersen.CountingPairs

/-! # The constant line, centered incidence columns and their orthogonal complement -/

noncomputable section
namespace BoundaryDomains.Bounds.Petersen

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Weighted
open scoped Matrix

theorem three_actions :
    (∀ c : ℝ, basic *ᵥ (fun _ => c) = fun _ => 5*c) ∧
    (∀ x : Fin 5 → ℝ, ∑ i, x i = 0 → basic *ᵥ (incidence *ᵥ x) = 0) ∧
    (∀ y : Fin 10 → ℝ, incidenceᵀ *ᵥ y = 0 → basic *ᵥ y = (3:ℝ) • y) := by
  refine ⟨fun c => ?_,fun x hx => ?_,fun y hy => ?_⟩
  · ext i
    change (∑ j, basic i j * c) = _
    rw [← Finset.sum_mul,incidence_degrees.2.2]
  · have hz : whole 5 *ᵥ x = 0 := by rw [constant_moment,hx]; rfl
    have ht : whole 10 *ᵥ (incidence *ᵥ x) = 0 := by
      rw [constant_moment,(incidence_sums x 0).1,hx,mul_zero]
      rfl
    have hu : incidenceᵀ *ᵥ (incidence *ᵥ x) = (3:ℝ) • x := by
      rw [mulVec_mulVec,incidence_products.2,add_mulVec,hz,zero_add,smul_mulVec,one_mulVec]
    rw [incidence_products.1,add_mulVec,sub_mulVec,ht,← mulVec_mulVec,hu,
      smul_mulVec,one_mulVec,mulVec_smul,zero_sub,neg_add_cancel]
  · have hs := (incidence_sums 0 y).2
    rw [hy] at hs
    have hz : whole 10 *ᵥ y = 0 := by
      rw [constant_moment,show ∑ i, y i = 0 by simpa using hs]
      rfl
    rw [incidence_products.1,add_mulVec,sub_mulVec,hz,← mulVec_mulVec,hy,
      mulVec_zero,sub_zero,zero_add,smul_mulVec,one_mulVec]

theorem split_spaces (x : Fin 10 → ℝ) :
    ∃ (c : ℝ) (v : Fin 5 → ℝ) (z : Fin 10 → ℝ),
      ∑ i, v i = 0 ∧ incidenceᵀ *ᵥ z = 0 ∧ x = (fun _ => c) + incidence *ᵥ v + z ∧
      basic *ᵥ x = (fun _ => 5*c) + (3:ℝ) • z := by
  let c := (∑ i, x i)/10
  let u := x - (fun _ : Fin 10 => c)
  have hu : ∑ i, u i = 0 := by
    simp [u,c,Finset.sum_sub_distrib]
    ring
  let v := ((1/3:ℝ) • (incidenceᵀ *ᵥ u))
  have hv : ∑ i, v i = 0 := by
    simp only [v,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,(incidence_sums 0 u).2,hu,mul_zero]
  have hw : whole 5 *ᵥ v = 0 := by rw [constant_moment,hv]; rfl
  let z := u-incidence *ᵥ v
  have hz : incidenceᵀ *ᵥ z = 0 := by
    dsimp only [z]
    rw [mulVec_sub,mulVec_mulVec,incidence_products.2,add_mulVec,hw,zero_add,
      smul_mulVec,one_mulVec]
    dsimp only [v]
    rw [smul_smul]
    norm_num
  have hx : x = (fun _ => c) + incidence *ᵥ v + z := by dsimp only [z,u]; abel
  refine ⟨c,v,z,hv,hz,hx,?_⟩
  conv => lhs; rw [hx,mulVec_add,mulVec_add,three_actions.1,three_actions.2.1 _ hv,
    three_actions.2.2 _ hz,add_zero]

end BoundaryDomains.Bounds.Petersen
