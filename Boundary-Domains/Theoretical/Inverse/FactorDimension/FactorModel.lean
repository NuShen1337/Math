import Theoretical.Inverse.Rectangular.RectangularCuts
import Theoretical.Inverse.Rectangular.RectangularComparison
import Theoretical.Inverse.FactorDimension.InverseSlice

/-! # The rank scale constructed from the trace and the complete unit ball -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

variable [Algebra ℂ R] {τ : R → ℂ}

theorem factor_model (h : Tracial.FiniteFactor τ) :
    ∃ D : Scale R, (∀ X, D.tr X = (τ X).re) ∧ ∀ X, CutAt τ X (D.rs X) := by
  have hc := RankRing.factorComparison R τ h
  have hs := RankRing.normalSupportCuts R τ h
  choose P hp using single_cuts hs
  let t : R →+ ℝ := {
    toFun := fun X => (τ X).re
    map_zero' := by simpa using congrArg Complex.re (h.normalized 0)
    map_add' := fun X Y => by rw [h.additive,Complex.add_re] }
  have hu : t 1=1 := by simpa [t] using congrArg Complex.re (h.normalized 1)
  have he (X Y : R) : t (X*Y) = t (Y*X) := congrArg Complex.re (h.cyclic _ _)
  have hf (X : R) : t (star X*X)=0 → X=0 := (h.faithful X).mp
  exact ⟨⟨t,hu,fun _ => tr_pos h,he,hf,P,fun X => (hp X).proj,fun X => (hp X).fixed,
    fun X => (hp X).kills,fun X => (hp X).same_trace h hs (hp _),
    fun _ _ => single_compare hc⟩,fun X => rfl,hp⟩

theorem factor_axis (h : Tracial.FiniteFactor τ) (hn : 1 ≤ n) :
    ∃ P, IsStarProjection P ∧ (n:ℝ) * (τ P).re = 1 := by
  have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨P,ha,hb,he⟩ := h.traces (n:ℝ)⁻¹ (by positivity) (inv_le_one_of_one_le₀ ht)
  exact ⟨P,⟨hb,ha⟩,by rw [he,Complex.ofReal_re,mul_inv_cancel₀ (by positivity)]⟩

end BoundaryDomains.Free
