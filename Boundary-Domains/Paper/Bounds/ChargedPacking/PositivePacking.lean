import Paper.Bounds.ChargedPacking.ApplyBudget
import Theoretical.Bounds.ChargedPacking.OrthogonalImage
import Theoretical.Bounds.ChargedPacking.SurvivingRank

/-! # Counting a spectral layer by the strict cap and the positive inertia -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}

variable [Fintype V] {W : Frames ℂ d r}

theorem positive_packing (he : ∀ i j, E i j → (W i)ᴴ*W j = 0)
    (hi : Uᴴ*U = 1) (hz : ∀ i, (Uᴴ*W i)ᴴ*(Uᴴ*W i) = 1)
    (hl : ∀ i, (W i-U*(Uᴴ*W i))ᴴ*(W i-U*(Uᴴ*W i)) ≤ (1/p) • (1 : Square (r i)))
    (hp : 4 ≤ p) (hs : 0 ≤ s) (hs' : s ≤ Fintype.card V)
    (hc : ∀ m, 0 < m → m ≤ d → optimum .complex E m 0 ≤ s) :
    (∑ i, (r i:ℝ)) ≤ s*Real.sqrt ((n:ℝ)^2+inertia E U W p) +
        4*Fintype.card V*d/p := by
  obtain ⟨X,hx,hu,ht,hf,hr⟩ := apply_budget U hp he
  have hp' : 0 < p := by linarith
  have h := Finset.sum_le_sum (s:=univ) fun i _ =>
    surviving_rank hp' hi (hz i) (hl i) hx hu hf
  rw [Finset.sum_add_distrib,Finset.sum_const,card_univ,nsmul_eq_mul] at h
  apply h.trans
  have ht := (image_cost hx ht hc).trans (mul_le_mul_of_nonneg_left hr hs)
  apply (add_le_add ht le_rfl).trans
  have hn := mul_le_mul_of_nonneg_right hs' (show 0 ≤ 2*(d:ℝ)/p by positivity)
  rw [mul_add]
  exact (add_le_add (add_le_add le_rfl hn) le_rfl).trans (le_of_eq (by ring))

end BoundaryDomains.Bounds.Budget
