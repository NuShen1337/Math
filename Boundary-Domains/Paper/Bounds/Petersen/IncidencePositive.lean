import Theoretical.Bounds.Petersen.ThreeSpaces

/-! # Positivity from the incidence decomposition, independently of the integer Gram witness -/

noncomputable section
namespace BoundaryDomains.Bounds.Petersen

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Weighted
open scoped Matrix

theorem incidence_form (x : Fin 10 → ℝ) :
    ∃ (c : ℝ) (v : Fin 5 → ℝ) (z : Fin 10 → ℝ),
      ∑ i, v i = 0 ∧ incidenceᵀ *ᵥ z = 0 ∧ x = (fun _ => c) + incidence *ᵥ v + z ∧
      x ⬝ᵥ (basic *ᵥ x) = 50*c^2 + 3*(z ⬝ᵥ z) := by
  obtain ⟨c,v,z,hv,hz,hx,hh⟩ := split_spaces x
  have hs := (incidence_sums 0 z).2
  rw [hz] at hs
  have h₁ : ∑ i, z i = 0 := by simpa using hs
  have h₂ : ∑ i, (incidence *ᵥ v) i = 0 := by rw [(incidence_sums v z).1,hv,mul_zero]
  have h₃ : (incidence *ᵥ v) ⬝ᵥ z = 0 := by
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,hz,zero_dotProduct]
  have h₄ (t : ℝ) : (fun _ => t) ⬝ᵥ z = 0 := by
    rw [dotProduct,← Finset.mul_sum,h₁,mul_zero]
  have h₅ (t : ℝ) : (incidence *ᵥ v) ⬝ᵥ (fun _ => t) = 0 := by
    rw [dotProduct,← Finset.sum_mul,h₂,zero_mul]
  have h₆ : (fun _ : Fin 10 => c) ⬝ᵥ (fun _ => 5*c) = 50*c^2 := by
    simp [dotProduct]
    ring
  refine ⟨c,v,z,hv,hz,hx,?_⟩
  rw [hh,hx]
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_eq_mul,h₆,h₅,h₄,h₃,
    dotProduct_comm z (fun _ => 5*c)]
  ring

theorem incidence_positive : basic.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · rw [incidence_products.1]
    exact ((whole_gram 10).isHermitian.sub
      (by simpa using (posSemidef_self_mul_conjTranspose incidence).isHermitian)).add
      (by simp)
  intro x
  obtain ⟨c,_,z,_,_,_,h⟩ := incidence_form x
  have hz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [star_trivial,h]
  positivity

end BoundaryDomains.Bounds.Petersen
