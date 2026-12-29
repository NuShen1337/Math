import Theoretical.Foundations.FiberWindow.FoldEstimate
import Theoretical.Foundations.Tables.Endpoints

/-! # Complement homomorphisms at a fixed window and at the limit -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {d n L : ℕ} {z t : ℝ} {F : Coeff} {A B P Q : Square d}

variable [Fintype V] [Fintype W]

theorem packing_window_le (f : Gᶜ →g Hᶜ) (F : Coeff) (d : ℕ)
    (hz : 0 ≤ z) (hl : ∀ i, (fiber f i).card ≤ L) (hs : ((L:ℝ)-1)*z < 1) :
    optimum F G.Adj d z ≤ optimum F H.Adj d ((L:ℝ)*z/(1-((L:ℝ)-1)*z)) := by
  obtain ⟨M,hp,he⟩ := optimum_attained F G.Adj d hz
  obtain ⟨R,hr,_,_,h⟩ := fold_at_window f hp hz hl hs
  have hc : score R = score M := by rw [score,h,score]
  exact he.symm.le.trans (hc.symm.le.trans hr.le_optimum)

theorem fiber_max (f : V → W) (i : W) : (fiber f i).card ≤ maxFiber f :=
  Finset.le_sup (f := fun j => (fiber f j).card) (mem_univ i)

theorem section_window_le (f : Gᶜ →g Hᶜ) (hf : Function.Injective f)
    (F : Coeff) (d : ℕ) (hz : 0 ≤ z) :
    optimum F G.Adj d z ≤ optimum F H.Adj d z := by
  have hm : ∀ i, (fiber f i).card ≤ 1 := by
    intro i
    exact card_le_one.mpr fun _ hu _ hv => hf ((fiber_eq hu).trans (fiber_eq hv).symm)
  simpa using packing_window_le f F d hz hm (by simp)

theorem small_fiber_window (L : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ z : ℝ, 0 < z ∧ ((L:ℝ)-1)*z < 1 ∧ (L:ℝ)*z/(1-((L:ℝ)-1)*z) ≤ w := by
  let z := w / (((L:ℝ)+1)*(1+w))
  have hz : 0 < z := by unfold z; positivity
  have he : ((L:ℝ)+1)*(1+w)*z = w := mul_div_cancel₀ _ (by positivity)
  have hs : ((L:ℝ)-1)*z < 1 := by
    unfold z
    rw [← mul_div_assoc,div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) L]
  refine ⟨z,hz,hs,?_⟩
  rw [div_le_iff₀ (sub_pos.mpr hs)]
  linarith [mul_pos hz hw]

theorem soft_fold_le (f : Gᶜ →g Hᶜ) (F : Coeff) : soft F G.Adj ≤ soft F H.Adj := by
  apply le_soft
  intro w hw
  obtain ⟨z,hz,hs,ht⟩ := small_fiber_window (maxFiber f) hw
  refine (soft_le_envelope F G.Adj hz).trans (envelope_le hz.le ?_)
  intro d hd M hp
  obtain ⟨R,hr,_,_,he⟩ := fold_at_window f hp hz.le (fiber_max f) hs
  have hc : score R = score M := by rw [score,he,score]
  exact hc.symm.le.trans ((hr.widen ht).le_envelope hd)

end BoundaryDomains.Flips
