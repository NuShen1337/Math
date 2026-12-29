import Theoretical.Foundations.Quartic.RealRoots

/-! # The two small-trace roots are distinct complex conjugates on the unit circle -/

noncomputable section
namespace BoundaryDomains.RankCost

open Complex Polynomial
open scoped Classical ComplexConjugate

theorem small_real :
    ∃ x : ℝ, smallTrace = (x:ℂ) ∧ x^2 < 4 := by
  refine ⟨(1-Real.sqrt 13)/2,by simp [smallTrace],?_⟩
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13),Real.sqrt_nonneg 13]

theorem nonreal_pair {z : ℂ} (hz : z ≠ 0) (ht : z+z⁻¹ = smallTrace) :
    conj z ≠ z ∧ conj z = z⁻¹ ∧ ‖z‖ = 1 := by
  obtain ⟨x,hx,hl⟩ := small_real
  have hn : conj z ≠ z := by
    intro he
    have hr := Complex.conj_eq_iff_re.mp he
    have hp : z.re ≠ 0 := fun h => hz (hr.symm.trans (by rw [h,ofReal_zero]))
    have hu : z.re + z.re⁻¹ = x := by
      apply Complex.ofReal_injective
      rw [ofReal_add,ofReal_inv,hr,ht,hx]
    have hq : z.re^2-x*z.re+1 = 0 := by
      rw [← hu,add_mul,inv_mul_cancel₀ hp];ring
    nlinarith [sq_nonneg (2*z.re-x)]
  have hi := (conj_pair hz (by rw [ht,hx,conj_ofReal])).resolve_left hn
  have hs : ‖z‖*‖z‖ = 1 := by
    calc
      _ = ‖z‖*‖conj z‖ := by rw [norm_conj]
      _ = 1 := by rw [← norm_mul,hi,mul_inv_cancel₀ hz,norm_one]
  exact ⟨hn,hi,by nlinarith [norm_nonneg z]⟩

theorem four_points :
    ∃ (r : ℝ) (z : ℂ) (σ : ℂ ≃+* ℂ), 3/2 < r ∧ (r:ℂ)+(r:ℂ)⁻¹ = largeTrace ∧
      z+z⁻¹ = smallTrace ∧ conj z ≠ z ∧ conj z = z⁻¹ ∧ ‖z‖ = 1 ∧ σ z = (r:ℂ) := by
  obtain ⟨r,hr,ht⟩ := real_expanding
  obtain ⟨σ,hs⟩ := trace_change
  let z := σ.symm (r:ℂ)
  have he : σ z = (r:ℂ) := σ.apply_symm_apply _
  have hz : z ≠ 0 := fun hh => (show (r:ℂ) ≠ 0 by exact_mod_cast (show r ≠ 0 by linarith))
    (he.symm.trans (by rw [hh,map_zero]))
  have hu : z+z⁻¹ = smallTrace := by
    apply σ.injective
    rw [map_add,map_inv₀,he,ht,hs]
  obtain ⟨h₁,h₂,h₃⟩ := nonreal_pair hz hu
  exact ⟨r,z,σ,hr,ht,hu,h₁,h₂,h₃,he⟩

end BoundaryDomains.RankCost
