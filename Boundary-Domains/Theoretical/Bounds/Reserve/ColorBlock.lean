import Theoretical.Bounds.Reserve.DirectSpace
import Theoretical.Bounds.Reserve.SimplexFrame

/-! # Norm and Gram entries for one vertex color -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

variable {g : V → Space d} {z : V → Space q} {c : V → Fin χ} {A : Fin p → Space (p-1)}

theorem raised_inner (hh : 0 ≤ h) (hp : reserve p ≤ 1/2) (ha : simplexForm A)
    (hg : ∀ v, ‖g v‖ = 1) (hz : ∀ v, ‖z v‖^2 ≤ reserve p / 2)
    (c : V → Fin χ) (v : V) (i j : Label p) :
    ⟪raised g z c A h v i,raised g z c A h v j⟫_ℝ =
      h/4 * (sign i.1 * sign j.1) + reserve p +
      (if i.1 = j.1 then (1/2 - reserve p) *
        (if i.2 = j.2 then 1 else -1 / ((p:ℝ)-1)) else 0) := by
  have hn : 0 ≤ reserve p / 2 := (sq_nonneg _).trans (hz v)
  unfold raised
  rw [combine_inner,main_inner hh,simplex_inner hp A ha,
    real_inner_self_eq_norm_sq,hg v,real_inner_self_eq_norm_sq]
  simp only [ite_true,Prod.mk.injEq,true_and,mul_one,one_pow,← sq,
    Real.sq_sqrt hn,Real.sq_sqrt (sub_nonneg.mpr (hz v))]
  ring

theorem raised_norm (hh : 0 ≤ h) (hp : reserve p ≤ 1/2) (ha : simplexForm A)
    (hg : ∀ v, ‖g v‖ = 1) (hz : ∀ v, ‖z v‖^2 ≤ reserve p / 2)
    (c : V → Fin χ) (v : V) (i : Label p) :
    ‖raised g z c A h v i‖^2 = 1/2 + h/4 := by
  rw [← real_inner_self_eq_norm_sq,raised_inner hh hp ha hg hz,← sq,sign_sq]
  simp only [ite_true]
  ring

theorem raised_distinct (hh : 0 ≤ h) {u v : V} (hc : c u ≠ c v)
    (g : V → Space d) (z : V → Space q) (A : Fin p → Space (p-1)) (i j : Label p) :
    ⟪raised g z c A h u i,raised g z c A h v j⟫_ℝ =
      h/4 * (sign i.1 * sign j.1 * ⟪g u,g v⟫_ℝ) + ⟪z u,z v⟫_ℝ := by
  unfold raised
  rw [combine_inner,main_inner hh]
  simp [hc]

end BoundaryDomains.Bounds.Bridge
