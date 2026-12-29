import Statement.Bounds.DoubleWidths.DoubleCoordinates
import Theoretical.Foundations.Coefficients.Density

/-! # Simultaneous rational approximation fixing every zero and one -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix RealBlocks Reduction
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n : ℕ} {t a : ℝ} {H B L : Square n} {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

open Filter Topology

theorem fixed_bits (x : ℝ) :
    ∃ f : ℕ → ℚ, Tendsto (fun j => (f j:ℝ)) atTop (𝓝 x) ∧
      (x = 0 → ∀ j, f j = 0) ∧ (x = 1 → ∀ j, f j = 1) := by
  by_cases h : x = 0
  · subst x
    exact ⟨fun _ => 0,by simp,by simp,by simp⟩
  by_cases g : x = 1
  · subst x
    exact ⟨fun _ => 1,by simp,by simp,by simp⟩
  obtain ⟨f,_,_,hf⟩ := Real.exists_seq_rat_strictMono_tendsto x
  exact ⟨f,hf,fun a => (h a).elim,fun a => (g a).elim⟩

theorem rational_close (hh : H.IsHermitian) (hr : ∀ i j, (H i j).im = 0) (ha : 0 < a) :
    ∃ L : Square n, L.IsHermitian ∧ (∀ i j, Coeff.rational.admits (L i j)) ∧
      ‖H-L‖ < a ∧ (∀ i j, H i j = 0 → L i j = 0) ∧ (∀ i j, H i j = 1 → L i j = 1) := by
  choose f ht hz ho using fixed_bits
  let A (k : ℕ) : Square n := Matrix.of fun i j => (f (H i j).re k:ℂ)
  have hlim : Tendsto A atTop (𝓝 H) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have hx : ((H i j).re : ℂ) = H i j := by apply Complex.ext <;> simp [hr]
    have h := (Complex.continuous_ofReal.tendsto _).comp (ht (H i j).re)
    simpa only [A,of_apply,Function.comp_def,Complex.ofReal_ratCast,hx] using h
  obtain ⟨k,hk⟩ := (hlim.eventually (Metric.ball_mem_nhds _ ha)).exists
  rw [dist_eq_norm,norm_sub_rev] at hk
  refine ⟨A k,?_,fun i j => ⟨_,rfl⟩,hk,?_,?_⟩
  · apply Matrix.ext
    intro i j
    have h : (H j i).re = (H i j).re := by
      simpa using congrArg Complex.re (hh.apply i j)
    simp [A,h]
  · intro i j h
    simp [A,h,hz _ rfl]
  · intro i j h
    simp [A,h,ho _ rfl]

end BoundaryDomains.Bounds.Spectral
