import Theoretical.Matrices

/-! Both directions of the correspondence with the seven-matrix and twist costs. -/

noncomputable section
namespace Fifteen
open Module Submodule LinearMap
open scoped InnerProductSpace ComplexConjugate Classical
open PackingToRank (Space)

variable {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

open BoundaryDomains PackingToRank Matrix
open scoped Matrix

variable {d : ℕ}

theorem evaluated_seven (U : Seven → Iso (Space d)) :
    cost seven U = sevenCost (fun i => mat (U (ui i))) (mat (U v)) (mat (U w)) := by
  rw [cost,Fintype.sum_sum_type,Fintype.sum_bool]
  change (∑ i, 1 * rk ((siteList i).residual U)) +
      (5 * rk (sumList.residual U) + 5 * rk (squareList.residual U)) = _
  rw [add_comm (5 * rk _),sevenCost]
  simp only [one_mul,site_eval,square_eval,sum_eval,← rank_lin,map_sub,lin_one,
    map_add,lin_mat,lin_star,map_sum,pow_two,lin_mul]

theorem evaluated_twist (U : Fin 3 → Iso (Space d)) :
    cost twist U = twistCost (mat (U 0)) (mat (U 1)) (mat (U 2)) := by
  rw [cost,Fin.sum_univ_four]
  change 1 * rk (scalarList.residual U) + 1 * rk ((commuteList 1).residual U) +
    1 * rk ((commuteList 2).residual U) + 1 * rk (defectList.residual U) = _
  simp only [one_mul,scalar_eval,commute_eval,defect_eval,twistCost,← rank_lin,map_sub,
    lin_one,map_smul,map_add,lin_mat,lin_star,lin_mul]

theorem seven_equivalence (d : ℕ) : costs seven d = sevenCosts d := by
  ext k
  constructor
  · rintro ⟨U,rfl⟩
    exact ⟨_,_,_,fun i => mat_mem (U (ui i)),mat_mem (U v),mat_mem (U w),(evaluated_seven U).symm⟩
  · rintro ⟨A,V,W,ha,hv,hw,rfl⟩
    choose a h using fun i => iso_of_mat (A i) (ha i)
    obtain ⟨b,hb⟩ := iso_of_mat _ hv
    obtain ⟨c,hc⟩ := iso_of_mat _ hw
    let U : Seven → Iso (Space d) := Sum.elim a (fun t => if t then c else b)
    refine ⟨U,?_⟩
    rw [evaluated_seven]
    change sevenCost (fun i => mat (a i)) (mat b) (mat c) = _
    simp_rw [h,hb,hc]

theorem twist_equivalence (d : ℕ) : costs twist d = twistCosts d := by
  ext k
  constructor
  · rintro ⟨U,rfl⟩
    exact ⟨_,_,_,mat_mem (U 0),mat_mem (U 1),mat_mem (U 2),(evaluated_twist U).symm⟩
  · rintro ⟨T,A,V,ht,ha,hv,rfl⟩
    obtain ⟨t,h₁⟩ := iso_of_mat _ ht
    obtain ⟨a,h₂⟩ := iso_of_mat _ ha
    obtain ⟨b,h₃⟩ := iso_of_mat _ hv
    refine ⟨![t,a,b],?_⟩
    rw [evaluated_twist]
    change twistCost (mat t) (mat a) (mat b) = _
    rw [h₁,h₂,h₃]

end Fifteen
end
