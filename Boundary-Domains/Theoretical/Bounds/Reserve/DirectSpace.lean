import Statement.Bounds.Bridge.DistanceTests
import Theoretical.Bounds.Reserve.BridgeSize
import Theoretical.Bounds.Anchors.SignAxis

/-! # Inner products on disjoint families of labelled coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

theorem combine_inner (x y : Space d) (z w : Space q) (b c b' c' : ℝ)
    (k l : Fin χ) (i j : Bool) (a a' : Space (p-1)) :
    ⟪combine (p := p) x z b c k i a,combine (p := p) y w b' c' l j a'⟫_ℝ =
      ⟪x,y⟫_ℝ + (⟪z,w⟫_ℝ + ((if k=l then b*b' else 0) +
        ((if k=l then c*c' else 0) + (if (k,i) = (l,j) then ⟪a,a'⟫_ℝ else 0)))) := by
  simp only [combine,PiLp.inner_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_prod_type,Real.inner_apply]
  cases i <;> cases j <;> simp [ite_mul,mul_ite,eq_comm (a := l) (b := k)]

theorem main_inner (hh : 0 ≤ h) (x y : Space d) (i j : Bool) :
    ⟪(sign i * Real.sqrt h / 2) • x,(sign j * Real.sqrt h / 2) • y⟫_ℝ =
      h/4 * (sign i * sign j * ⟪x,y⟫_ℝ) := by
  rw [real_inner_smul_left,real_inner_smul_right]
  linear_combination sign i * sign j * ⟪x,y⟫_ℝ / 4 * Real.sq_sqrt hh

theorem simplex_inner (hp : reserve p ≤ 1/2) (A : Fin p → Space (p-1))
    (ha : simplexForm A) (i j : Fin p) :
    ⟪Real.sqrt (1/2 - reserve p) • A i, Real.sqrt (1/2 - reserve p) • A j⟫_ℝ =
      (1/2 - reserve p) * (if i = j then 1 else -1 / ((p:ℝ)-1)) := by
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,
    Real.sq_sqrt (sub_nonneg.mpr hp),ha i j]

end BoundaryDomains.Bounds.Bridge
